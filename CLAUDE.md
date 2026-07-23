# CLAUDE.md

This file provides guidance to Claude Code (claude.ai/code) when working with code in this repository.

## What this repo is

A TLA⁺ formal specification modeling the handshake and messaging protocol of the
Model Context Protocol (MCP) between clients and servers. It is a learning/modeling
project, not an application — there is no source code to build or a test suite in
the conventional sense; "testing" here means parsing the spec and model-checking it
with TLC.

- `MCP.tla` — the actual specification, hand-written. This is the file to edit.
- `MCP.tex` — LaTeX output auto-generated from `MCP.tla` by the `tla2tex` tool.
  Never hand-edit; regenerate it instead (see below).
- `MCP.pdf` — compiled PDF of `MCP.tex`, also generated output.

## Toolchain

TLA⁺ tools (SANY parser, TLC model checker, tla2tex) are available as a bundled jar
via the VS Code TLA⁺ extension:

```
TLA_TOOLS=/home/sergio/.vscode/extensions/tlaplus.vscode-ide-*/tools/tla2tools.jar
```

Common commands (run from the repo root):

```bash
# Parse / type-check the spec (fast sanity check after any edit)
java -cp "$TLA_TOOLS" tla2sany.SANY MCP.tla

# Model-check the spec with TLC — requires a .cfg file (none is checked in;
# create one alongside MCP.tla, e.g. MCP.cfg, with SPECIFICATION/INIT/NEXT
# and CONSTANT values for MaxRequests, MaxClients, MaxServers) before running:
java -cp "$TLA_TOOLS" tlc2.TLC MCP.tla -config MCP.cfg

# Regenerate MCP.tex/MCP.pdf from MCP.tla after changing the spec
java -cp "$TLA_TOOLS" tla2tex.TLA MCP.tla
pdflatex MCP.tex
```

Keep small constant bounds (e.g. `MaxRequests`, `MaxClients`, `MaxServers` = 2–3)
when model-checking — this spec has multiple unbounded `\E` quantifications over
clients/servers per action, and state-space size grows fast.

## Spec architecture (`MCP.tla`)

The model is a set of clients and servers communicating asynchronously over
per-client message channels (`channel : [ClientsIds -> Seq(Message)]`, i.e. one
FIFO queue per client, shared for both directions of that client's traffic).

State variables:
- `clients` — per-client record: `id`, `state` (`stopped/start/initilizing/ready`), `serverId`.
- `servers` — per-server record: `id`, `state` (`stopped/start/ready`), `clients` (set of connected client ids).
- `channel` — per-client message queue.
- `messagePendingToSend` — per-client counter used to allocate the next request `id` and cap total requests via `MaxRequests`.

Protocol flow modeled by the actions (see `Next`), in the order a client/server
pair actually progresses through them:
1. `StartClient` / `StartServer` — independent bring-up.
2. `StablishConnection` — client picks a started server and registers with it.
3. `ClientSendInitilize` → `ServerHandleInitilize` → `ClientHandleInitialization`
   — the MCP `initialize` handshake (request, response, then client emits the
   `initilized` notification), after which both sides reach `ready`.
4. `ClientSendMessage` / `ServerHandleMessage` / `ClientHandleResponse` — steady-state
   traffic once ready (`ping`, `tools/list`, `tools/call` requests and
   `tools/list_changed`/`roots/list_changed` notifications), gated so a pending
   `initialize` message at the head of the channel blocks other traffic.

Correctness properties:
- `TypeOk` — structural type invariant, plus `MessageOk` per-message shape
  validation keyed on `messageType` (request/response/notification each imply a
  particular `id`, `method` set, `source`, and `destination`).
- `ClientServerLinkConsistent`, `ReadyImpliesServerReady` — safety invariants
  beyond typing (bidirectional client↔server bookkeeping stays consistent; a
  client can't be `ready` while its server isn't).
- `Fairness` / `FairSpec` — weak fairness is asserted only over the handshake
  actions (start, connect, initialize round-trip), deliberately *not* over
  steady-state traffic actions — clients are never obligated to send optional
  pings/tool calls. This is what makes the liveness properties below provable
  without forcing infinite traffic.
- `ClientsEventuallyReady`, `ServersEventuallyReady` — liveness properties (`~>`)
  checked under `FairSpec`, not `Spec`.

When extending the protocol (new methods, new message types, new states), update
in lockstep: the relevant `*States`/`*Methods` set, `MessageOk`, `TypeOk`, the
action(s) that produce/consume the new messages, `Next`, and — if the new action
is part of a liveness-relevant flow — `Fairness`.
