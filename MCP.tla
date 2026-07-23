---- MODULE MCP ----

EXTENDS Integers, Sequences

CONSTANTS
    MaxRequests, \* Bound the number of request to tests the model
    MaxClients, \* Bound the number of clients
    MaxServers \* Bound the number of Servers

ASSUME
    MaxRequests \in Nat  \* The Max number of request should be a Natural Number


ClientStates == {"stopped","start","initilizing","ready"}
ServerStates == {"stopped","start","ready"}
TypesOfMessages == {"request","response","notification"}
MessageIds == 1..MaxRequests
ClientsIds == 1..MaxClients
ServerIds == 1..MaxServers
ClientMethods == {"initialize","ping","tools/list","tools/call"}
ServerMethods == {"initialize","ping","sampling/createMessage",
                  "roots/list","responding/request"}
NoticationMethods == {"initilized","tools/list_changed","roots/list_changed"}

VARIABLES
    clients, \* Set of Clients
    servers, \* Set of Servers
    channel, \* Client to Server Queue
    messagePendingToSend \* Per-client next request id / send budget

NoId == 0 \* Sentinel id for notifications, outside MessageIds (1..MaxRequests)

Message == [
    messageType : TypesOfMessages,
    id : MessageIds \cup {NoId},
    method : ClientMethods \cup ServerMethods \cup NoticationMethods,
    source : ClientsIds \cup ServerIds,
    destination : ClientsIds \cup ServerIds
]

MessageOk(m) ==
    \/ /\ m.messageType = "request"
       /\ m.id \in MessageIds
       /\ m.method \in ClientMethods
       /\ m.source \in ClientsIds
       /\ m.destination \in ServerIds
    \/ /\ m.messageType = "response"
       /\ m.id \in MessageIds
       /\ m.method \in ServerMethods
       /\ m.source \in ServerIds
       /\ m.destination \in ClientsIds
    \/ /\ m.messageType = "notification"
       /\ m.id = NoId
       /\ m.method \in NoticationMethods
       /\ m.source \in ClientsIds \cup ServerIds
       /\ m.destination \in ClientsIds \cup ServerIds

TypeOk ==
    /\ clients \in [ClientsIds -> [id: ClientsIds,
                                   state : ClientStates,
                                   serverId : ServerIds \cup {-1}]]
    /\ servers \in [ServerIds -> [id: ServerIds,
                                  state : ServerStates,
                                  clients : SUBSET ClientsIds]]
    /\ channel \in [ClientsIds -> Seq(Message)]
    /\ \A c \in ClientsIds :
          \A i \in 1..Len(channel[c]) : MessageOk(channel[c][i])
    /\ messagePendingToSend \in [ClientsIds -> MessageIds]

Init ==
    /\ clients = [i \in 1..MaxClients |->
                     [id |-> i, state |-> "stopped", serverId |-> -1]]
    /\ servers = [i \in 1..MaxServers |->
                     [id |-> i, state |-> "stopped", clients |-> {}]]
    /\ channel = [i \in 1..MaxClients |-> <<>>]
    /\ messagePendingToSend = [i \in 1..MaxClients |-> 1]

(***************************************************************************)
(* Handshake                                                              *)
(***************************************************************************)

StartClient(client) ==
    /\ clients[client.id].state = "stopped"
    /\ clients' = [clients EXCEPT ![client.id].state = "start"]
    /\ UNCHANGED <<servers,channel,messagePendingToSend>>

StartServer(server) ==
    /\ servers[server.id].state = "stopped"
    /\ servers' = [servers EXCEPT ![server.id].state = "start"]
    /\ UNCHANGED <<clients,channel,messagePendingToSend>>

StablishConnection(client, server) ==
    /\ clients[client.id].state = "start" \* Both Client and server must be started
    /\ servers[server.id].state = "start" \* Both Client and server must be started
    /\ clients[client.id].serverId = -1 \* it shouldn't have any server assigned
    /\ client.id \notin servers[server.id].clients
    /\ clients' = [clients EXCEPT ![client.id].serverId = server.id]
    /\ servers' = [servers EXCEPT ![server.id].clients = @ \cup {client.id}]
    /\ UNCHANGED <<channel,messagePendingToSend>>

ClientSendInitilize(client) ==
    /\ clients[client.id].state = "start"
    /\ clients[client.id].serverId \in ServerIds
    /\ client.id \in servers[clients[client.id].serverId].clients
    /\ messagePendingToSend[client.id] < MaxRequests
    /\ channel' = [channel EXCEPT ![client.id] = Append(@,
           [messageType |-> "request",
            id |-> messagePendingToSend[client.id],
            method |-> "initialize",
            source |-> client.id,
            destination |-> clients[client.id].serverId])]
    /\ clients' = [clients EXCEPT ![client.id].state = "initilizing"]
    /\ messagePendingToSend' =
           [messagePendingToSend EXCEPT ![client.id] = @ + 1]
    /\ UNCHANGED  <<servers>>

ServerHandleInitilize(server,client) ==
    /\ servers[server.id].state \in {"start","ready"}
    /\ channel[client.id] # <<>>
    /\ LET topMessage == Head(channel[client.id]) IN 
            /\  topMessage.source = client.id
            /\  clients[topMessage.source].state = "initilizing"
            /\  topMessage.messageType = "request"
            /\  topMessage.method = "initialize"
            /\  topMessage.source \in servers[server.id].clients
            /\  topMessage.destination = server.id
            /\  channel' = [channel EXCEPT ![client.id] = Append(Tail(@),
                    [messageType |-> "response",
                     id |-> topMessage.id,
                     method |-> "initialize",
                     source |-> topMessage.destination,
                     destination |-> topMessage.source])]
    /\ IF servers[server.id].state = "start"
       THEN servers' = [servers EXCEPT ![server.id].state = "ready"]
       ELSE UNCHANGED servers
    /\ UNCHANGED <<clients,messagePendingToSend>>

ClientHandleInitialization(client) ==
    /\ clients[client.id].state = "initilizing"
    /\ servers[client.serverId].state = "ready"
    /\ channel[client.id] # <<>>
    /\ LET topMessage == Head(channel[client.id]) IN
        /\  topMessage.destination = client.id
        /\  clients[topMessage.destination].state = "initilizing"
        /\  topMessage.messageType = "response"
        /\  topMessage.method = "initialize"
        /\  topMessage.source = clients[client.id].serverId
        /\  channel' = [channel EXCEPT ![client.id] = Append(Tail(@),
                [messageType |-> "notification",
                 id |-> NoId,
                 method |-> "initilized",
                 source |-> topMessage.destination,
                 destination |-> topMessage.source])]
    /\ clients' = [clients EXCEPT ![client.id].state = "ready"]
    /\ UNCHANGED <<servers,messagePendingToSend>>

ClientSendMessage(client, server, nMessage, nMethod) ==
    /\ clients[client.id].state = "ready"
    /\ servers[server.id].state = "ready"
    /\ client.serverId = server.id
    /\ messagePendingToSend[client.id] < MaxRequests
    /\ nMessage \in {"request","notification"}
    /\ IF nMessage = "request"
       THEN nMethod \in {"ping","tools/list","tools/call"}
       ELSE nMethod \in {"tools/list_changed","roots/list_changed"}
    /\ IF channel[client.id] # <<>>
       THEN LET topMessage == Head(channel[client.id]) IN
            /\ topMessage.method # "initialize"
       ELSE TRUE
    /\ IF nMessage # "notification"
       THEN
         /\ channel' = [channel EXCEPT ![client.id] = Append(@,
                [messageType |-> "request",
                 id |-> messagePendingToSend[client.id],
                 method |-> nMethod,
                 source |-> client.id,
                 destination |-> server.id])]
         /\ messagePendingToSend' =
                [messagePendingToSend EXCEPT ![client.id] = @ + 1]
       ELSE
         /\ channel' = [channel EXCEPT ![client.id] = Append(@,
                [messageType |-> "notification",
                 id |-> NoId,
                 method |-> nMethod,
                 source |-> client.id,
                 destination |-> server.id])]
         /\ messagePendingToSend' =
                [messagePendingToSend EXCEPT ![client.id] = @ + 1]
    /\ UNCHANGED <<clients,servers>>

ServerHandleMessage(client,server) == 
    /\ clients[client.id].state = "ready"
    /\ servers[server.id].state = "ready"
    /\ client.serverId = server.id
    /\ channel[client.id] # <<>>
    /\ LET topMessage == Head(channel[client.id]) IN
        /\ topMessage.method # "initialize"
        /\ topMessage.messageType \in {"request","notification"}
        /\ IF topMessage.messageType = "request"
           THEN channel' = [channel EXCEPT ![client.id] = Append(Tail(@),
                    [messageType |-> "response",
                     id |-> topMessage.id,
                     method |-> "responding/request",
                     source |-> server.id,
                     destination |-> client.id])]
           ELSE channel' = [channel EXCEPT ![client.id] = Tail(@)]
    /\ UNCHANGED <<clients,servers,messagePendingToSend>>

ClientHandleResponse(client,server) ==
    /\ clients[client.id].state = "ready"
    /\ servers[server.id].state = "ready"
    /\ client.serverId = server.id
    /\ channel[client.id] # <<>>
    /\ LET topMessage == Head(channel[client.id]) IN
        /\ topMessage.destination = client.id
        /\ topMessage.messageType = "response"
        /\ topMessage.method = "responding/request"
        /\ topMessage.source = server.id
        /\ channel' = [channel EXCEPT ![client.id] = Tail(@)]
    /\ UNCHANGED <<clients,servers,messagePendingToSend>>

(***************************************************************************)
(* Safety invariants beyond TypeOk                                         *)
(***************************************************************************)

\* Every client assigned to a server is recorded as one of that server's clients.
ClientServerLinkConsistent ==
    \A c \in ClientsIds :
        clients[c].serverId # -1 => c \in servers[clients[c].serverId].clients

\* A client can only be "ready" if its server is also "ready".
ReadyImpliesServerReady ==
    \A c \in ClientsIds :
        clients[c].state = "ready" => servers[clients[c].serverId].state = "ready"

(***************************************************************************)
(* Next state and Spec                                                     *)
(***************************************************************************)

vars == <<clients, servers, channel, messagePendingToSend>>

Next ==
    \/ \E c \in ClientsIds : StartClient(clients[c])
    \/ \E s \in ServerIds : StartServer(servers[s])
    \/ \E c \in ClientsIds, s \in ServerIds : StablishConnection(clients[c], servers[s])
    \/ \E c \in ClientsIds : ClientSendInitilize(clients[c])
    \/ \E s \in ServerIds, c \in ClientsIds : ServerHandleInitilize(servers[s], clients[c])
    \/ \E c \in ClientsIds : ClientHandleInitialization(clients[c])
    \/ \E c \in ClientsIds, s \in ServerIds,
          nMessage \in {"request","notification"},
          nMethod \in {"ping","tools/list","tools/call",
                       "tools/list_changed","roots/list_changed"} :
        ClientSendMessage(clients[c], servers[s], nMessage, nMethod)
    \/ \E c \in ClientsIds, s \in ServerIds :
          ServerHandleMessage(clients[c], servers[s])
    \/ \E c \in ClientsIds, s \in ServerIds :
          ClientHandleResponse(clients[c], servers[s])

Spec == Init /\ [][Next]_vars

(***************************************************************************)
(* Fairness and liveness                                                   *)
(*                                                                         *)
(* Spec alone permits infinite stuttering, so no liveness property can    *)
(* hold without fairness obligating the handshake to keep making          *)
(* progress whenever it's enabled. ClientSendMessage/ServerHandleMessage/  *)
(* ClientHandleResponse (steady-state traffic) are deliberately left      *)
(* unfair: clients are never obligated to send optional pings/tool calls. *)
(***************************************************************************)

Fairness ==
    /\ \A c \in ClientsIds : WF_vars(StartClient(clients[c]))
    /\ \A s \in ServerIds : WF_vars(StartServer(servers[s]))
    /\ \A c \in ClientsIds, s \in ServerIds :
          WF_vars(StablishConnection(clients[c], servers[s]))
    /\ \A c \in ClientsIds : WF_vars(ClientSendInitilize(clients[c]))
    /\ \A s \in ServerIds, c \in ClientsIds :
          WF_vars(ServerHandleInitilize(servers[s], clients[c]))
    /\ \A c \in ClientsIds : WF_vars(ClientHandleInitialization(clients[c]))

FairSpec == Spec /\ Fairness

\* Every client that starts eventually completes the handshake and becomes ready.
ClientsEventuallyReady ==
    \A c \in ClientsIds : (clients[c].state = "start") ~> (clients[c].state = "ready")

\* Once a server has been picked by at least one client, it eventually becomes ready.
\* (Not every server is guaranteed a client, so "eventually ready" cannot be
\* claimed unconditionally for all servers -- only for ones actually in use.)
ServersEventuallyReady ==
    \A s \in ServerIds : (servers[s].clients # {}) ~> (servers[s].state = "ready")

====
