import AmendedSpec

/-!
# Axiom audit for the niche-paper-1 statement layer

Run after `AmendedSpec.lean` compiles, the same way Ohta's `AuditOpenAI.lean`
is run by his `build.sh` (direct `lean` invocation on the LEAN_PATH):

    lean AuditAmended.lean

Expected output at milestone 1 (honest signal, not a failure of the audit):
* `AmendedProperties.hasFiniteMass` and `amendedJointExistence` should list
  only `propext`, `Classical.choice`, `Quot.sound` — IF their proofs check
  as written (they are complete but uncompiled at milestone 1).
* `jointExistence_amended_boundary` and `Reconstructed.mixture_integrable`
  will additionally list `sorryAx` — they are stated with `sorry` proofs at
  this milestone, and the audit exists precisely so that this shows.

The paper may claim a result only when its line here shows exactly the three
standard axioms.
-/

#print axioms YangMills.Hierarchy.AmendedProperties.hasFiniteMass
#print axioms YangMills.amendedJointExistence
#print axioms YangMills.jointExistence_amended_boundary
#print axioms YangMills.Hierarchy.Reconstructed.mixture_integrable
