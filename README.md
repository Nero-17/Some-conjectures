# Sun-Problem-2-11-Q495

Work in progress. This snapshot may contain unverified modules.
The prime number estimates come from RequestProject.PNT at the pinned dependency revision.

Use the pinned Lean toolchain and lake-manifest.json on Linux. Check all inputs and build all modules with the following commands.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build $(sed -n "s/^import //p" Joint.lean)
lake env lean --trust=0 Joint.lean
lake env leanchecker -v $(sed -n "s/^import //p" Joint.lean)
```
