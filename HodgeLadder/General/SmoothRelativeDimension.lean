module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.FunctionField
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.AffineRelativeDimension

/-!
# The relative dimension of a smooth morphism of smooth varieties

Rung `smooth-relative-dimension` (G0 of `docs/sketches/smooth-tied-charts.md`). Let
`g : X' ⟶ X` be a morphism in `Over (Spec ℂ)` with `g.left` smooth, `X'.left` integral, and the
structure maps smooth of relative dimensions `d` and `d'`. Then `d ≤ d'` and `g.left` is smooth
of the single relative dimension `d' - d`.

Upstream's `Smooth.exists_smoothOfRelativeDimension` and
`isStandardSmoothOfRelativeDimension_eq` give a constant relative dimension only for maps to
`Spec ℂ`, and Mathlib has the composition `smoothOfRelativeDimension_comp` but no
constant-dimension result for a smooth morphism between two schemes. The proof here works one
chart at a time. Near a point of `X'`, `g` is standard smooth of some relative dimension `n` on
affine opens `V ⊆ g⁻¹ U` (Mathlib's `Smooth.exists_isStandardSmooth`); then
`g.resLE U V e : V ⟶ U` is smooth of relative dimension `n` (upstream's
`smoothOfRelativeDimension_resLE_of_isStandardSmooth`), and the two factorizations

    V ⟶ U ⟶ X ⟶ Spec ℂ        and        V ⟶ X' ⟶ Spec ℂ

of the same morphism are smooth of relative dimensions `n + (0 + d)` and `0 + d'`. The open `V`
is integral and nonempty, so upstream's `SmoothOfRelativeDimension.dim_eq` identifies both
numbers with `dim V`, which gives `n + d = d'` in every chart. No basic-open shrink is needed:
the relative dimension of `X ⟶ Spec ℂ` enters through the scheme-level composition, where
Mathlib's `smoothOfRelativeDimension_comp` does the shrinking.

Integrality of `X` and smoothness of `X ⟶ Spec ℂ` beyond the relative-dimension class are not
used; the proof uses integrality of `X'.left` for a base point and for `dim_eq` on the open
`V`; some hypothesis on `X'` is needed, since the empty scheme is smooth of every relative
dimension and then `d ≤ d'` fails.

## Main results

* `HodgeLadder.add_eq_of_isStandardSmoothOfRelativeDimension_appLE`: on any standard smooth chart
  of `g`, the relative dimension `n` satisfies `n + d = d'`.
* `HodgeLadder.smoothOfRelativeDimension_sub`: `d ≤ d'` and
  `SmoothOfRelativeDimension (d' - d) g.left`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry RingHom

namespace HodgeLadder

variable {X X' : Over (Spec ↧ℂ)} [IsIntegral X'.left]

/-- On a nonempty standard smooth chart of `g : X' ⟶ X`, the relative dimension `n` of the chart
satisfies `n + d = d'`: the composite `V ⟶ U ⟶ X ⟶ Spec ℂ` equals `V ⟶ X' ⟶ Spec ℂ`, the first is
smooth of relative dimension `n + (0 + d)`, the second of `0 + d'`, and upstream's
`SmoothOfRelativeDimension.dim_eq` on the integral open `V` makes both equal to `dim V`. -/
theorem add_eq_of_isStandardSmoothOfRelativeDimension_appLE (g : X' ⟶ X) {d d' : ℕ}
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d' X'.hom]
    {U : X.left.Opens} (hU : IsAffineOpen U) {V : X'.left.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g.left ⁻¹ᵁ U) {x : X'.left} (hx : x ∈ V) {n : ℕ}
    (h : (g.left.appLE U V e).hom.IsStandardSmoothOfRelativeDimension n) : n + d = d' := by
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have := smoothOfRelativeDimension_resLE_of_isStandardSmooth g.left hU hV e h
  have heq : g.left.resLE U V e ≫ U.ι ≫ X.hom = V.ι ≫ X'.hom := by
    rw [Scheme.Hom.resLE_comp_ι_assoc, Over.w]
  have : SmoothOfRelativeDimension (n + (0 + d)) (V.ι ≫ X'.hom) := heq ▸ inferInstance
  have : Smooth (V.ι ≫ X'.hom) := SmoothOfRelativeDimension.smooth (0 + d') _
  have e₁ := SmoothOfRelativeDimension.dim_eq (V.ι ≫ X'.hom) (n + (0 + d))
  have e₂ := SmoothOfRelativeDimension.dim_eq (V.ι ≫ X'.hom) (0 + d')
  omega

/-- **A smooth morphism of smooth varieties has constant relative dimension `d' - d`.** For
`g : X' ⟶ X` in `Over (Spec ℂ)` with `g.left` smooth, `X'.left` integral, `X ⟶ Spec ℂ` smooth of
relative dimension `d` and `X' ⟶ Spec ℂ` smooth of relative dimension `d'`, one has `d ≤ d'` and
`g.left` is smooth of relative dimension `d' - d` (Mathlib's `SmoothOfRelativeDimension`: standard
smooth of relative dimension `d' - d` on affine charts around every point of `X'`). -/
theorem smoothOfRelativeDimension_sub (g : X' ⟶ X) [Smooth g.left] {d d' : ℕ}
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension d' X'.hom] :
    d ≤ d' ∧ SmoothOfRelativeDimension (d' - d) g.left := by
  obtain ⟨x₀⟩ : Nonempty X'.left := inferInstance
  obtain ⟨U₀, hU₀, V₀, hV₀, hx₀, e₀, hs₀⟩ := Smooth.exists_isStandardSmooth g.left x₀
  obtain ⟨n₀, hn₀⟩ := RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs₀
  have h₀ := add_eq_of_isStandardSmoothOfRelativeDimension_appLE (d := d) (d' := d') g hU₀ hV₀
    e₀ hx₀ hn₀
  refine ⟨by omega, ⟨fun x ↦ ?_⟩⟩
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ := Smooth.exists_isStandardSmooth g.left x
  obtain ⟨n, hn⟩ := RingHom.IsStandardSmooth.exists_isStandardSmoothOfRelativeDimension hs
  have h := add_eq_of_isStandardSmoothOfRelativeDimension_appLE (d := d) (d' := d') g hU hV e hx
    hn
  refine ⟨U, hU, V, hV, hx, e, ?_⟩
  rwa [show d' - d = n by omega]

end HodgeLadder
