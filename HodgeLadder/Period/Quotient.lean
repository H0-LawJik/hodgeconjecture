module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The quotient of `ℂ` by the lattice of a period pair

For every `PeriodPair L`, the quotient `ℂ ⧸ L.lattice.toAddSubgroup` (the `QuotientAddGroup`
spelling, with the quotient topology) is compact and Hausdorff. Mathlib at the pin states
closedness of the lattice on the `Submodule ℤ` spelling (`PeriodPair.isClosed_lattice`) and infers
neither `CompactSpace` nor `T2Space` for the quotient. This module supplies the closedness in the
instance form `QuotientAddGroup.instT3Space` reads, so `T2Space` is inferred, and compactness as an
instance: the projection `QuotientAddGroup.mk` is continuous, `Λ`-periodic and surjective, so its
range `univ` is compact by `IsZLattice.isCompact_range_of_periodic`.

The spelling `ℂ ⧸ L.lattice` (the `Submodule ℤ` quotient) equals this type with the same topology
by `rfl` at default transparency and differs from it at reducible transparency; instance search
keys on the `toAddSubgroup` spelling used here.

## Main results

* `HodgeLadder.Period.isClosed_lattice_toAddSubgroup`: instance, `Λ` is closed as an
  `AddSubgroup` of `ℂ`.
* `HodgeLadder.Period.compactSpace_quotient`: instance, `ℂ ⧸ Λ` is compact (rung
  `period-quotient-compact`).
* Tests: `T2Space` and `CompactSpace` are inferred for `ℂ ⧸ Λ`.
-/

@[expose] public section

namespace HodgeLadder.Period

/-- The lattice of a period pair is closed as an `AddSubgroup` of `ℂ`, in the instance form
`QuotientAddGroup.instT3Space` reads (`PeriodPair.isClosed_lattice` on the `toAddSubgroup`
spelling). -/
instance isClosed_lattice_toAddSubgroup (L : PeriodPair) :
    IsClosed (L.lattice.toAddSubgroup : Set ℂ) := L.isClosed_lattice

/-- For every period pair, `ℂ ⧸ Λ` is compact: the image of the continuous, `Λ`-periodic,
surjective projection `QuotientAddGroup.mk` is compact by `IsZLattice.isCompact_range_of_periodic`.
Rung `period-quotient-compact`. -/
instance compactSpace_quotient (L : PeriodPair) :
    CompactSpace (ℂ ⧸ L.lattice.toAddSubgroup) := by
  have h := IsZLattice.isCompact_range_of_periodic L.lattice
    (fun z : ℂ ↦ (z : ℂ ⧸ L.lattice.toAddSubgroup)) continuous_quot_mk
    (fun z w hw ↦ by
      rw [QuotientAddGroup.eq_iff_sub_mem]; simpa using hw)
  rw [Set.range_eq_univ.mpr QuotientAddGroup.mk_surjective] at h
  exact ⟨h⟩

/-! ### Tests -/

/-- Test: `ℂ ⧸ Λ` is Hausdorff by instance search (through `QuotientAddGroup.instT3Space` and
`isClosed_lattice_toAddSubgroup`). -/
example (L : PeriodPair) : T2Space (ℂ ⧸ L.lattice.toAddSubgroup) := inferInstance

/-- Test: `ℂ ⧸ Λ` is compact by instance search. -/
example (L : PeriodPair) : CompactSpace (ℂ ⧸ L.lattice.toAddSubgroup) := inferInstance

end HodgeLadder.Period
