module

public import HodgeLadder.Supported.PullbackTransport
public import HodgeLadder.Tests.SupportedPullback

/-!
# A nonzero instance of the supported pullback through the singular comparison

Rung `supported-pullback-transport`. `supportedEquivPair_supportedPullback` holds at `α = 0` as
`0 = 0`, so it needs a nonzero instance. Along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, with support the whole
space, in degree zero, the right side `relativeCohomologyMap` of the singular class of some `α`
is nonzero: the left side is `supportedEquivPair` (an equivalence) of the nonzero supported
pullback of `supportedPullback_prodFst_ne_zero`. Positive degrees and proper supports are rung
`supported-pullback-transport-test`.

## Main results

* `HodgeLadder.Tests.relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero`
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry ComplexPoint
  AlgebraicTopology.Singular
open HodgeLadder.Cup HodgeLadder.Supported

namespace HodgeLadder.Tests

/-- Upstream's `openParacompactSpace` on ℙ¹, as a local instance for the test below. -/
local instance projectiveLine_openParacompactSpace_transport :
    ∀ U : Opens (ComplexPoint projectiveLine), ParacompactSpace U :=
  openParacompactSpace projectiveLine

attribute [local instance] p1p1_openParacompactSpace in
set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Non-vacuity of `supportedEquivPair_supportedPullback`**: along pr₁ : ℙ¹ × ℙ¹ ⟶ ℙ¹, with
support the whole space, some `α` in degree zero has nonzero image under `relativeCohomologyMap`
of the map of pairs given by pr₁, applied to its singular class. -/
theorem relativeCohomologyMap_prodFst_supportedEquivPair_ne_zero :
    ∃ α : H_[⊤]^0(projectiveLine; ℚ),
      relativeCohomologyMap ℚ 0
        (TopPair.ofSubsetHom (pointMap (prod.fst : p1p1 ⟶ projectiveLine))
          (fun _ ha => compl_le_of_preimage_subset (prod.fst : p1p1 ⟶ projectiveLine) ⊤ ⊤
            (Set.subset_univ _) ha))
        (supportedEquivPair projectiveLine ⊤ 0 α) ≠ 0 := by
  have : Smooth p1p1.hom := smooth_p1p1
  obtain ⟨α, hα⟩ := supportedPullback_prodFst_ne_zero
  refine ⟨α, ?_⟩
  rw [← supportedEquivPair_supportedPullback _ ⊤ ⊤ (Set.subset_univ _)]
  intro h
  exact hα ((supportedEquivPair p1p1 ⊤ 0).injective (h.trans (map_zero _).symm))

end HodgeLadder.Tests

end
