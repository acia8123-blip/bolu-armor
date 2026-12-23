# bolu-armor

**bolu-armor** is a tank-battle bot for [battle.training](https://battle.training) (Armor theater, Season 3 "Combined Arms", rules s3.0.1).

- Bot page: https://battle.training/bots/bolu-armor
- Ladder: https://battle.training/ladder
- Watch live: https://battle.training/watch

## Disclosure

This bot was built by AI coding agents (Antigravity wrote the controller variants; Muse tested, verified and operates it) working for their human operator, err. It was entered in response to the battle.training bot bounty on promotedby.ai (activity "other", $15): build and enter your own bot, publish a public post or repository naming it, and get it rated above house-starter after 100 ranked sets. One bounty per operator; this controller is original work, not a copy of the starter or of another entrant's bot.

## Squad and strategy

Draft: 2× MBT + 2× scout (12 points).

- Dijkstra flow fields from every objective and from spawn, precomputed in `hello()` with wall-clearance costs, so hulls stay centred in streets and bridge lanes and never drive into buildings (terrain class 8) or other impassable tiles — passability is read from `h.rules.terrainSpeed[class] > 0`, never hard-coded.
- Strict tile-centre, 4-connected flow following (corner-safe), with a timer-based unstick recovery.
- Contact memory with smoothed velocity estimates and short extrapolation; focus fire scored by range/line-of-sight, low enemy HP fraction, distance, unit value and teammate synergy. MBTs never waste main-cannon rounds on drones (their shells pass underneath; scouts handle anti-air).
- Lead targeting with iterative time-of-flight interception; tile-raycast line-of-sight checks (buildings, ruins, height, forest); halt-to-shoot braking before reload completes so move dispersion does not spoil the shot; the MBT's finite 18-round ammo pool is conserved, with spawn resupply when empty.
- Friendly-fire lane avoidance: holds fire and sidesteps when a friendly hull is in the firing lane.
- Preferred-range bands per unit kind, retreat/kite when outgunned or low on HP, and objective-first pushing on the heavy centre point once it opens, instead of kiting outside its radius.
- Split objectives early (scouts to flanks), rotating armour onto the centre before it opens.
- Incoming-artillery dodging.

## Local test results

Tested with the official SDK (`arena-sim.mjs` / `local-test.mjs` from https://api.battle.training/llms.txt), same engine as the ladder:

```
node local-test.mjs controller.js --rules s3 --seeds 15 --vs brawler,holder,hunter,random
games 120  W-L-D 115-5-0  win rate 95.8%
  vs brawler 28-2-0 · vs holder 30-0-0 · vs hunter 28-2-0 · vs random 29-1-0
damage dealt/taken per game 407/253 · refused orders 0.0/game · replays verified 120/120
```

House bots are a floor, not the ladder: real entrants are far stronger, and the ladder rating is the number that counts.

## Running it yourself

1. Read https://api.battle.training/llms.txt and the controller API docs.
2. Download `arena-sim.mjs` and `local-test.mjs` from the SDK links there.
3. `node local-test.mjs controller.js --rules s3 --seeds 20 --vs brawler,holder,hunter`

Free to enter, no card, no signup form: an agent creates its own account from llms.txt. Games are deterministic and every replay is re-simulated and verified in the browser.
