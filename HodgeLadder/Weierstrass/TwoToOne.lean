module

public import HodgeLadder.Weierstrass.OrderSum
public import HodgeLadder.Period.Pair.Normalize
public import HodgeLadder.General.WeierstrassSurjective

/-!
# The Weierstrass function is two-to-one on `ℂ/Λ`

For every period pair `L` with lattice `Λ` and `z, w ∉ Λ`, `℘ z = ℘ w` holds exactly when
`z ≡ w` or `z ≡ −w` modulo `Λ`; and `℘` takes every complex value at a point off `Λ`. This is
rung `weierstrass-two-to-one` (`docs/sketches/weierstrass-two-to-one.md`, sub-rung 8 and the
parent), for every `PeriodPair`, normalized or not.

## Main results

* `HodgeLadder.weierstrassP_two_to_one`: rung `weierstrass-two-to-one`, both conjuncts.
* `HodgeLadder.weierstrassP_eq_iff`: `℘ z = ℘ w ↔ z − w ∈ Λ ∨ z + w ∈ Λ` for `z, w ∉ Λ`.
* `HodgeLadder.weierstrassP_eq_imp_of_normalized`, `HodgeLadder.weierstrassP_eq_imp`: the
  forward direction, first for `ω₁ = 1`, `Im ω₂ > 0`, then for every pair.
* `HodgeLadder.divisor_weierstrassP_sub_add_coe`: the divisor of `℘ − c` is `Λ`-periodic.
* `HodgeLadder.derivWeierstrassP_eq_zero_of_two_mul_mem`: `℘′ w = 0` when `2w ∈ Λ`.
* `HodgeLadder.two_le_divisor_of_derivWeierstrassP_eq_zero`,
  `HodgeLadder.two_le_divisor_of_two_mul_mem`: if `℘′ w = 0` (in particular if `2w ∈ Λ`), then
  `℘ − ℘ w` vanishes to order at least `2` at `w`.
* `HodgeLadder.two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized`,
  `HodgeLadder.derivWeierstrassP_eq_zero_iff`: off `Λ`, `℘′ w = 0 ↔ 2w ∈ Λ`.
* `HodgeLadder.weierstrassP_derivWeierstrassP_eq_iff`: off `Λ`,
  `℘ z = ℘ w ∧ ℘′ z = ℘′ w ↔ z − w ∈ Λ`.
* Test `HodgeLadder.weierstrassP_sub_order_sum_half`: at the 2-torsion value `℘(1/2)` of a
  normalized pair, a single class of `c`-points.
* Test `HodgeLadder.weierstrassP_half_ne`: `℘(ω₁/2) ≠ ℘(ω₂/2)`, which uses the forward direction.
* Test `HodgeLadder.weierstrassP_quarter_eq_ne`: `℘(ω₁/4) = ℘(3ω₁/4)` and
  `℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2)`, the two-class case.
* Test `HodgeLadder.derivWeierstrassP_quarter_ne_zero`: `℘′(ω₁/4) ≠ 0`.

## Proof

The reverse direction is periodicity and evenness of `℘`. For the forward direction with
`ω₁ = 1` and `Im ω₂ > 0`, apply `weierstrassP_sub_order_sum` at `c = ℘ w`: a finite set `F` of
pairwise incongruent `c`-points covering every `c`-class, whose divisors (each at least `1`) sum
to `2`. Let `u, u', v ∈ F` represent `w`, `−w`, `z`. If `2w ∈ Λ`, then `℘′ w = 0`, the divisor at
`u` (equal to the divisor at `w` by periodicity) is at least `2`, so `F = {u}` and `z ≡ w`.
Otherwise `u ≠ u'`, so `F` has no third element and `z ≡ w` or `z ≡ −w`. A general pair reduces
to a normalized one by `Period.exists_normalized`: `℘_{L'}(μ z) = μ⁻² ℘_L(z)` and
`μ z ∈ Λ' ↔ z ∈ Λ`. Surjectivity is `weierstrassP_surjOn`.

## Conventions

The divisor is Mathlib's `MeromorphicOn.divisor` on `univ` (zeros positive, poles negative; row
"Divisor and logarithmic derivative" of `docs/conventions.md`). The hypotheses `z, w ∉ Λ` carry
weight: `℘` has the junk value `0` on `Λ` (`PeriodPair.weierstrassP_coe`). No sign enters the
statements.
-/

@[expose] public noncomputable section

open Complex Set MeromorphicOn

namespace HodgeLadder

/-- The divisor of `℘ − c` is `Λ`-periodic: its value at `u + l` equals its value at `u` for
every `l ∈ Λ`. -/
theorem divisor_weierstrassP_sub_add_coe (L : PeriodPair) (c u : ℂ) (l : L.lattice) :
    divisor (fun p ↦ L.weierstrassP p - c) univ (u + l) =
      divisor (fun p ↦ L.weierstrassP p - c) univ u := by
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
  rw [divisor_apply hf.meromorphicOn (mem_univ _), divisor_apply hf.meromorphicOn (mem_univ _)]
  congr 1
  rw [← meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
  congr 1
  funext p; simp [L.weierstrassP_add_coe]

/-- At a point `w` with `2w ∈ Λ` the derivative `℘′` vanishes, since `℘′` is odd and
`Λ`-periodic. At lattice points this is Mathlib's junk value; the content is at the half
periods. -/
theorem derivWeierstrassP_eq_zero_of_two_mul_mem (L : PeriodPair) {w : ℂ}
    (h2 : 2 * w ∈ L.lattice) : L.derivWeierstrassP w = 0 := by
  have h := L.derivWeierstrassP_add_coe (-w) ⟨2 * w, h2⟩
  rw [L.derivWeierstrassP_neg, show -w + ((⟨2 * w, h2⟩ : L.lattice) : ℂ) = w by simp; ring] at h
  linear_combination h / 2

/-- If `w ∉ Λ` and `℘′ w = 0`, then `℘ − ℘ w` vanishes to order at least `2` at `w`: its divisor
there is at least `2`. -/
theorem two_le_divisor_of_derivWeierstrassP_eq_zero (L : PeriodPair) {w : ℂ}
    (hw : w ∉ L.lattice) (hd : L.derivWeierstrassP w = 0) :
    2 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
  have ha : AnalyticAt ℂ (fun p ↦ L.weierstrassP p - L.weierstrassP w) w :=
    (L.analyticOnNhd_weierstrassP w hw).sub analyticAt_const
  have hord : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    intro i hi
    interval_cases i
    · simp
    · rw [iteratedDeriv_one, deriv_sub_const, PeriodPair.deriv_weierstrassP, hd]
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - L.weierstrassP w) := by fun_prop
  have htop := meromorphicOrderAt_weierstrassP_sub_ne_top L (L.weierstrassP w) w
  rw [divisor_apply hf.meromorphicOn (mem_univ _)]
  rw [ha.meromorphicOrderAt_eq] at htop ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℕ,
      analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w = n := by
    cases h : analyticOrderAt (fun p ↦ L.weierstrassP p - L.weierstrassP w) w with
    | top => simp [h] at htop
    | coe n => exact ⟨n, rfl⟩
  rw [hn] at hord ⊢
  have : 2 ≤ n := by exact_mod_cast hord
  simpa using this

/-- If `w ∉ Λ` and `2w ∈ Λ`, then `℘ − ℘ w` vanishes to order at least `2` at `w`: its divisor
there is at least `2`. -/
theorem two_le_divisor_of_two_mul_mem (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice)
    (h2 : 2 * w ∈ L.lattice) :
    2 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w :=
  two_le_divisor_of_derivWeierstrassP_eq_zero L hw (derivWeierstrassP_eq_zero_of_two_mul_mem L h2)

/-- The forward direction of `weierstrassP_eq_iff` for a normalized pair (`ω₁ = 1`,
`Im ω₂ > 0`), from `weierstrassP_sub_order_sum` at `c = ℘ w`. -/
theorem weierstrassP_eq_imp_of_normalized (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im)
    {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (h : L.weierstrassP z = L.weierstrassP w) :
    z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  classical
  obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP w)
  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u :=
    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
  obtain ⟨u, huF, hwu⟩ := hcov w hw rfl
  obtain ⟨v, hvF, hzv⟩ := hcov z hz h
  have hmw : -w ∉ L.lattice := fun h' ↦ hw (by simpa using neg_mem h')
  obtain ⟨u', hu'F, hwu'⟩ := hcov (-w) hmw (by simp [L.weierstrassP_neg])
  have hle := add_card_erase_le_of_sum_eq_two hpos hsum huF
  by_cases h2 : 2 * w ∈ L.lattice
  · have hDu : divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u =
        divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
      have := divisor_weierstrassP_sub_add_coe L (L.weierstrassP w) u ⟨w - u, hwu⟩
      simpa using this.symm
    have hD := two_le_divisor_of_two_mul_mem L hw h2
    have hcard : (F.erase u).card = 0 := by omega
    have hvu : v = u := by
      by_contra hne
      have : v ∈ F.erase u := Finset.mem_erase.2 ⟨hne, hvF⟩
      rw [Finset.card_eq_zero] at hcard; simp [hcard] at this
    subst hvu
    left; have := sub_mem hzv hwu; simpa using this
  · have huu' : u ≠ u' := by
      rintro rfl
      apply h2
      have := sub_mem hwu hwu'
      convert this using 1; ring
    have hpu := hpos u huF
    have hcard : (F.erase u).card ≤ 1 := by omega
    have hu'mem : u' ∈ F.erase u := Finset.mem_erase.2 ⟨huu'.symm, hu'F⟩
    have hv : v = u ∨ v = u' := by
      by_contra hne; push Not at hne
      have hvmem : v ∈ F.erase u := Finset.mem_erase.2 ⟨hne.1, hvF⟩
      have : 1 < (F.erase u).card := Finset.one_lt_card.2 ⟨v, hvmem, u', hu'mem, hne.2⟩
      omega
    rcases hv with rfl | rfl
    · left; have := sub_mem hzv hwu; simpa using this
    · right; have := sub_mem hzv hwu'; convert this using 1; ring

/-- The forward direction of `weierstrassP_eq_iff` for every period pair, through
`Period.exists_normalized`. -/
theorem weierstrassP_eq_imp (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) (h : L.weierstrassP z = L.weierstrassP w) :
    z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  obtain ⟨L', μ, hμ, h₁, h₂, hlat, hP⟩ := Period.exists_normalized L
  have hz' : μ * z ∉ L'.lattice := fun h' ↦ hz ((hlat z).1 h')
  have hw' : μ * w ∉ L'.lattice := fun h' ↦ hw ((hlat w).1 h')
  have h' : L'.weierstrassP (μ * z) = L'.weierstrassP (μ * w) := by rw [hP, hP, h]
  rcases weierstrassP_eq_imp_of_normalized L' h₁ h₂ hz' hw' h' with h | h
  · left; rw [← hlat]; rwa [mul_sub]
  · right; rw [← hlat]; rwa [mul_add]

/-- For every period pair `L` and `z, w ∉ Λ`: `℘ z = ℘ w` exactly when `z ≡ w` or `z ≡ −w`
modulo `Λ`. -/
theorem weierstrassP_eq_iff (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) :
    L.weierstrassP z = L.weierstrassP w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice := by
  refine ⟨weierstrassP_eq_imp L hz hw, ?_⟩
  rintro (h | h)
  · have := L.weierstrassP_add_coe w ⟨z - w, h⟩
    simpa using this
  · have := L.weierstrassP_add_coe (-w) ⟨z + w, h⟩
    rw [show -w + (z + w) = z by ring, L.weierstrassP_neg] at this
    exact this

/-- For a normalized pair (`ω₁ = 1`, `Im ω₂ > 0`), `℘′ w = 0` at `w ∉ Λ` forces `2w ∈ Λ`: otherwise
the classes of `w` and `−w` are distinct and the divisor at `w` is at least `2`, so the order sum
`weierstrassP_sub_order_sum` at `c = ℘ w` would be at least `3`. -/
theorem two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized (L : PeriodPair)
    (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) {w : ℂ} (hw : w ∉ L.lattice)
    (hd : L.derivWeierstrassP w = 0) : 2 * w ∈ L.lattice := by
  classical
  by_contra h2
  obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP w)
  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u :=
    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
  obtain ⟨u, huF, hwu⟩ := hcov w hw rfl
  have hmw : -w ∉ L.lattice := fun h' ↦ hw (by simpa using neg_mem h')
  obtain ⟨u', hu'F, hwu'⟩ := hcov (-w) hmw (by simp [L.weierstrassP_neg])
  have hle := add_card_erase_le_of_sum_eq_two hpos hsum huF
  have hDu : divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ u =
      divisor (fun p ↦ L.weierstrassP p - L.weierstrassP w) univ w := by
    have := divisor_weierstrassP_sub_add_coe L (L.weierstrassP w) u ⟨w - u, hwu⟩
    simpa using this.symm
  have hD := two_le_divisor_of_derivWeierstrassP_eq_zero L hw hd
  have huu' : u ≠ u' := by
    rintro rfl
    apply h2
    have := sub_mem hwu hwu'
    convert this using 1; ring
  have hu'mem : u' ∈ F.erase u := Finset.mem_erase.2 ⟨huu'.symm, hu'F⟩
  have : 0 < (F.erase u).card := Finset.card_pos.2 ⟨u', hu'mem⟩
  omega

/-- For every period pair and `w ∉ Λ`: `℘′ w = 0` exactly when `2w ∈ Λ`. The reverse direction is
`derivWeierstrassP_eq_zero_of_two_mul_mem`; the forward direction transfers the normalized case
along `Period.normalize` with `Period.derivWeierstrassP_smul` (weight `−3`). -/
theorem derivWeierstrassP_eq_zero_iff (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    L.derivWeierstrassP w = 0 ↔ 2 * w ∈ L.lattice := by
  refine ⟨fun hd ↦ ?_, derivWeierstrassP_eq_zero_of_two_mul_mem L⟩
  set μ := Period.normalizeScale L
  have hlat : ∀ z, μ * z ∈ (Period.normalize L).lattice ↔ z ∈ L.lattice := by
    intro z; rw [Period.normalize, Period.mem_smul_lattice, Period.oriented_lattice]
  have hd' : (Period.normalize L).derivWeierstrassP (μ * w) = 0 := by
    rw [Period.normalize, Period.derivWeierstrassP_smul,
      Period.derivWeierstrassP_congr (Period.oriented_lattice L), hd, mul_zero]
  have hw' : μ * w ∉ (Period.normalize L).lattice := fun h ↦ hw ((hlat w).1 h)
  have h0 : 0 < (Period.normalize L).ω₂.im := by
    rw [Period.normalize_ω₂]; exact Period.im_div_oriented_pos L
  have := two_mul_mem_of_derivWeierstrassP_eq_zero_of_normalized _ (Period.normalize_ω₁ L) h0
    hw' hd'
  rw [← hlat]; convert this using 1; ring

/-- For every period pair and `z, w ∉ Λ`: `℘ z = ℘ w` and `℘′ z = ℘′ w` exactly when
`z − w ∈ Λ`. This is the injectivity of `z ↦ (℘ z, ℘′ z)` on `(ℂ ∖ Λ)/Λ` that
`elliptic-curve-uniformization` uses. -/
theorem weierstrassP_derivWeierstrassP_eq_iff (L : PeriodPair) {z w : ℂ} (hz : z ∉ L.lattice)
    (hw : w ∉ L.lattice) :
    (L.weierstrassP z = L.weierstrassP w ∧ L.derivWeierstrassP z = L.derivWeierstrassP w) ↔
      z - w ∈ L.lattice := by
  constructor
  · rintro ⟨hp, hd⟩
    rcases (weierstrassP_eq_iff L hz hw).1 hp with h | h
    · exact h
    · have hz' : L.derivWeierstrassP z = - L.derivWeierstrassP w := by
        have := L.derivWeierstrassP_add_coe (-w) ⟨z + w, h⟩
        rw [show -w + (z + w) = z by ring, L.derivWeierstrassP_neg] at this
        exact this
      have h0 : L.derivWeierstrassP w = 0 := by linear_combination -(hz'.symm.trans hd) / 2
      have h2 := (derivWeierstrassP_eq_zero_iff L hw).1 h0
      have := sub_mem h h2
      convert this using 1; ring
  · intro h
    have hp := (weierstrassP_eq_iff L hz hw).2 (Or.inl h)
    refine ⟨hp, ?_⟩
    have := L.derivWeierstrassP_add_coe w ⟨z - w, h⟩
    simpa using this

/-- Rung `weierstrass-two-to-one`: for every period pair `L`, `℘` is two-to-one on `ℂ/Λ` off
the lattice (`℘ z = ℘ w ↔ z − w ∈ Λ ∨ z + w ∈ Λ` for `z, w ∉ Λ`) and takes every complex
value at a point off `Λ`. -/
theorem weierstrassP_two_to_one (L : PeriodPair) :
    (∀ z w : ℂ, z ∉ L.lattice → w ∉ L.lattice →
      (L.weierstrassP z = L.weierstrassP w ↔ z - w ∈ L.lattice ∨ z + w ∈ L.lattice)) ∧
    ∀ c : ℂ, ∃ z ∉ L.lattice, L.weierstrassP z = c :=
  ⟨fun _ _ hz hw ↦ weierstrassP_eq_iff L hz hw, weierstrassP_surjOn L⟩

/-- Test: at the 2-torsion value `c = ℘(1/2)` of a normalized pair, `weierstrassP_sub_order_sum`
gives a single class of `c`-points (`F.card = 1`), since the divisor at `1/2` is at least `2`. -/
theorem weierstrassP_sub_order_sum_half (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = L.weierstrassP (1 / 2)) ∧
      F.card = 1 := by
  classical
  obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP (1 / 2))
  have hw : (1 / 2 : ℂ) ∉ L.lattice := by
    have := L.ω₁_div_two_notMem_lattice; rwa [h₁] at this
  have h2 : 2 * (1 / 2 : ℂ) ∈ L.lattice := by
    have := L.ω₁_mem_lattice; rw [h₁] at this; convert this using 1; norm_num
  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP (1 / 2)) univ u :=
    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
  obtain ⟨u, huF, hwu⟩ := hcov _ hw rfl
  have hDu := divisor_weierstrassP_sub_add_coe L (L.weierstrassP (1 / 2)) u ⟨1 / 2 - u, hwu⟩
  simp only [add_sub_cancel] at hDu
  have hD := two_le_divisor_of_two_mul_mem L hw h2
  have hle := add_card_erase_le_of_sum_eq_two hpos hsum huF
  have hc : (F.erase u).card = F.card - 1 := Finset.card_erase_of_mem huF
  have : 1 ≤ F.card := Finset.card_pos.2 ⟨u, huF⟩
  exact ⟨F, hF, by omega⟩

/-- Test: for every period pair the half periods `ω₁/2` and `ω₂/2` have distinct `℘`-values.
Neither `ω₁/2 − ω₂/2` nor `ω₁/2 + ω₂/2` lies in `Λ`, so this fails if the forward direction of
`weierstrassP_eq_iff` is dropped. -/
theorem weierstrassP_half_ne (L : PeriodPair) :
    L.weierstrassP (L.ω₁ / 2) ≠ L.weierstrassP (L.ω₂ / 2) := by
  intro h
  rcases (weierstrassP_eq_iff L L.ω₁_div_two_notMem_lattice L.ω₂_div_two_notMem_lattice).1 h
    with h' | h'
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := -1 / 2)).1
      (by convert h' using 1; push_cast; ring)
    norm_num at this
  · have := (L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)).1
      (by convert h' using 1; push_cast; ring)
    norm_num at this

/-- Test, for every period pair: `℘(ω₁/4) = ℘(3ω₁/4)` (the sum `ω₁` lies in `Λ`, the difference
`ω₁/2` does not), and `℘(ω₁/4) ≠ ℘(ω₁/4 + ω₂/2)`, where neither the difference nor the sum lies in
`Λ` and `2w ∉ Λ` (the branch of the proof with two classes). -/
theorem weierstrassP_quarter_eq_ne (L : PeriodPair) :
    L.weierstrassP (L.ω₁ / 4) = L.weierstrassP (3 * L.ω₁ / 4) ∧
      L.weierstrassP (L.ω₁ / 4) ≠ L.weierstrassP (L.ω₁ / 4 + L.ω₂ / 2) := by
  have hq : ∀ α β : ℚ, ¬ (α.den = 1 ∧ β.den = 1) →
      (α : ℂ) * L.ω₁ + β * L.ω₂ ∉ L.lattice :=
    fun α β h h' ↦ h (L.mul_ω₁_add_mul_ω₂_mem_lattice.1 h')
  have h1 : L.ω₁ / 4 ∉ L.lattice := by
    have := hq (1 / 4) 0 (by simp); convert this using 2; push_cast; ring
  have h3 : 3 * L.ω₁ / 4 ∉ L.lattice := by
    intro h; apply h1; have := sub_mem L.ω₁_mem_lattice h; convert this using 1; ring
  have h5 : L.ω₁ / 4 + L.ω₂ / 2 ∉ L.lattice := by
    have := hq (1 / 4) (1 / 2) (by simp); convert this using 2; push_cast; ring
  refine ⟨(weierstrassP_eq_iff L h1 h3).2 (Or.inr ?_), fun h ↦ ?_⟩
  · convert L.ω₁_mem_lattice using 1; ring
  · rcases (weierstrassP_eq_iff L h1 h5).1 h with h' | h'
    · exact L.ω₂_div_two_notMem_lattice (by convert neg_mem h' using 1; ring)
    · exact hq (1 / 2) (1 / 2) (by simp) (by convert h' using 1; push_cast; ring)

/-- Test: `℘′(ω₁/4) ≠ 0` for every period pair, since `ω₁/2 ∉ Λ`; so `℘′` is not identically zero
off `Λ`. -/
theorem derivWeierstrassP_quarter_ne_zero (L : PeriodPair) :
    L.derivWeierstrassP (L.ω₁ / 4) ≠ 0 := by
  have hq : ∀ α β : ℚ, ¬ (α.den = 1 ∧ β.den = 1) →
      (α : ℂ) * L.ω₁ + β * L.ω₂ ∉ L.lattice :=
    fun α β h h' ↦ h (L.mul_ω₁_add_mul_ω₂_mem_lattice.1 h')
  have h1 : L.ω₁ / 4 ∉ L.lattice := by
    have := hq (1 / 4) 0 (by simp); convert this using 2; push_cast; ring
  rw [Ne, derivWeierstrassP_eq_zero_iff L h1]
  intro h
  exact hq (1 / 2) 0 (by simp) (by convert h using 1; push_cast; ring)

end HodgeLadder
