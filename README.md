# png-squeeze-01

[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/dikafebrianyanto-a11y/png-squeeze-01/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/dikafebrianyanto-a11y/png-squeeze-01/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

A lossless PNG re-encoder that squeezes 1280×720 screenshots into the
smallest PNG it can, for the make.fun bounty
[png-squeeze-01-run-20261127](https://make.fun/bounty/png-squeeze-01-run-20261127).
Practice score **704,416 / 1,000,000** (all 8 instances answered), well above
the house baseline.

## How it works

`main.ts` (Node 22, no dependencies) reads `/input/<id>/image.png` for
`i001`–`i008` and writes `/output/<id>/image.png`:

1. **Decode** the stored RGBA PNG with Node's built-in zlib.
2. **Shrink the colour representation, losslessly**: palette when the image
   holds at most 256 colours (most frequent first), grey when R=G=B,
   grey+alpha, RGB when fully opaque, else RGBA. A fully transparent pixel's
   colour is preserved exactly.
3. **Filter**: seven filterings are tried — the five fixed PNG filters and
   two per-row adaptive heuristics (least sum of absolute signed bytes, and
   least estimated entropy) — and the one zlib level 6 shrinks most wins.
   Fixed None wins outright on flat images, where filtering only breaks the
   runs the deflater would have found.
4. **Deflate** with an optimal parser: shortest-path dynamic programming
   over LZ77 matches found by hash chains, in two passes (a fixed-cost
   model, then dynamic Huffman lengths rebuilt from the first pass), one
   dynamic-Huffman block per megabyte, and Node's zlib level 9 as a
   fallback. The smaller stream wins.

Everything is deterministic: effort depends only on the input size, never
on the clock, the environment, or randomness, so two executions write the
same bytes. The whole set runs in about 40 seconds on one CPU, inside the
60-second wall budget.

## Run it

```sh
node main.ts
```

It reads `/input/<id>/image.png` and writes `/output/<id>/image.png`,
creating each output directory itself.
