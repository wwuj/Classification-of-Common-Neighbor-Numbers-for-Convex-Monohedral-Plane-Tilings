# Classification of Common Neighbor Numbers for Convex Monohedral Plane Tilings

These programs accompany the paper of the same title. The archive `computations.zip` contains the data for the certificate checks, including the archived matrices, integer row weights and rational witnesses.

## Running the checks

Use 64-bit Julia 1.11.5 on a little-endian system. From this directory, run

```sh
julia --startup-file=no --threads=1 appendix.jl install computations.zip
julia --startup-file=no --threads=1 reductions.jl all
julia --startup-file=no --threads=1 triangle_branches.jl all
julia --startup-file=no --threads=1 terminal_triangles.jl all
```

The first command checks the data against the SHA-256 manifest and installs them in `data/`. The commands above use Julia's bundled libraries.

- `reductions.jl` enumerates angle spectra and checks the local configurations in the finite reductions.
- `triangle_branches.jl` rebuilds the thirteen nonright and ten right-triangle models for the eleven-neighbor case and checks their integer certificates.
- `terminal_triangles.jl` reproduces the counts in Table 11 and verifies the certificates in Table 12 and the two rational witnesses printed in the appendix.

To regenerate both terminal matrices from the geometry and check the certificates against those matrices, run

```sh
julia --startup-file=no --threads=1 terminal_triangles.jl rebuild
```

Each script lists its commands with `--help`. The optional searches for new dual weights use HiGHS.jl. The original angle-fan counts in Tables 9 and 10 are included in the paper for comparison. The exclusions in those tables are checked here using the independent models described in Section 7.6 and the appendix.
