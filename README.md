# Sun-Problem-A39i-Q494

Work in progress. This snapshot may contain unverified modules.
The modularity and cusp order criteria for eta quotients are explicit hypotheses (Rouse and Webb, p. 2). The divisibility theorem is independent of these criteria.

Use the pinned Lean toolchain and lake-manifest.json on Linux. Check all inputs and build all modules with the following commands.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build $(sed -n "s/^import //p" Joint.lean)
lake env lean --trust=0 Joint.lean
lake env leanchecker -v Q494 OMAReductions OMAStatements
```
