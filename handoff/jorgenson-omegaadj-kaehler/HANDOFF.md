# Hand-off to the Jorgenson session: omegaAdj ≅ Kähler (work in progress)

These files were developed against `jorgenson/branch` at `dac24c29`. They are stored here only
as a transport; they are **not** built on this branch, because they sit outside `RequestProject/`.

To use them on `jorgenson/branch`:

    git checkout origin/codex/mumford-branch -- handoff/jorgenson-omegaadj-kaehler
    cp -r handoff/jorgenson-omegaadj-kaehler/{RequestProject,Verification,verification} .
    rm -r handoff

Status:
- Neither target is reached yet: no `DerivativeFrameAtlas` for `omegaAdj` and no Kähler iso.
- The ten modules in `RequestProject/Jorgenson/OmegaAdjKaehler/` build. The audit is clean:
  30 axiom reports within [propext, Classical.choice, Quot.sound]. See the receipt.
- `wip/Atlas.lean.wip` does not build and contains one `sorry`; it is not a module.
- `OmegaAdjKaehler/README.md` has the route, the remaining steps and the Euler-sequence sign convention.
  The remaining steps are the atlas assembly (a heartbeat issue in the statement) and nondegeneracy.
