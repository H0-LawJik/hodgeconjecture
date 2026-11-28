module

public import HodgeLadder.Rect.ArgumentPrinciple
public import HodgeLadder.Rect.Periodic
public import HodgeLadder.Period.FundamentalRectangle

/-!
# The orders of ℘ − c over a fundamental rectangle sum to 2

For a period pair with `ω₁ = 1` and `Im ω₂ > 0` and any `c : ℂ`, the `c`-points of the Weierstrass
function `℘` off the lattice `Λ` fall into finitely many classes modulo `Λ`, and the orders of
`℘ − c` at one representative of each class add up to `2`. This is sub-rung 7 of
`weierstrass-two-to-one` (`docs/sketches/weierstrass-two-to-one.md`), an exact equality.

## Main results

* `HodgeLadder.weierstrassP_sub_order_sum`: rung `weierstrass-order-sum`.
* `HodgeLadder.weierstrassP_sub_order_sum_card`: the same set has one or two elements.
* `HodgeLadder.divisor_weierstrassP_sub_of_mem`: the divisor of `℘ − c` is `−2` on `Λ`.
* `HodgeLadder.divisor_weierstrassP_sub_ne_zero_iff`, `HodgeLadder.divisor_weierstrassP_sub_pos`:
  off `Λ` the divisor is nonzero exactly at the `c`-points, and positive there.
* `HodgeLadder.logDeriv_weierstrassP_sub_add_coe`: `logDeriv (℘ − c)` is `Λ`-periodic.
* `HodgeLadder.countable_weierstrassP_eq`: the `c`-points form a countable set.
* `HodgeLadder.meromorphicOrderAt_weierstrassP_sub_of_mem`,
  `HodgeLadder.meromorphicOrderAt_weierstrassP_sub_ne_top`: the order is `−2` on `Λ` and finite
  everywhere.
* Test `HodgeLadder.gaussianPair_order_sum_zero`: at `(1, i)` and `c = 0`, one or two classes of
  zeros of `℘` off `ℤ[i]` with total order `2`.
* Test `HodgeLadder.weierstrassP_sub_order_sum_quarter`,
  `HodgeLadder.gaussianPair_order_sum_quarter`: at `c = ℘(1/4)` the theorem forces two classes of
  simple `c`-points.
* `HodgeLadder.add_card_erase_le_of_sum_eq_two`: the counting bound behind that test.

## Proof

Let `f = ℘ − c` and `S = Λ ∪ {z ∉ Λ | ℘ z = c}`, a countable `Λ`-invariant set. By
`exists_fundamental_rect` pick a corner `a` such that the boundary of the rectangle `R` from `a` to
`w = a + 1 + (Im ω₂) I` misses `S + Λ`; then `f` is analytic and nonzero on the boundary, and the
argument principle (`rectIntegral_logDeriv_of_meromorphic`) gives
`rectIntegral (logDeriv f) a w = 2πi · Σᶠ u ∈ R°, divisor f u`. The integrand has periods `1` and
`ω₂`, so the left side is `0` (`rectIntegral_eq_zero_of_periodic`). The support of the divisor in
`R°` is finite. Exactly one lattice point lies in `R°` (`existsUnique_lattice_mem_Ioo`), with
divisor `−2` (`PeriodPair.order_weierstrassP`); the other points of the support are the `c`-points
in `R°`, which form `F`, so `Σ_{u ∈ F} divisor f u = 2`. They are a complete, irredundant set of
representatives of the `c`-points modulo `Λ` by `mem_Ioo_representatives`.

## Conventions

The divisor is Mathlib's `MeromorphicOn.divisor` on `univ`: a zero of multiplicity `m` counts `+m`,
a pole of order `m` counts `−m` (row "Divisor and logarithmic derivative" of
`docs/conventions.md`). The value `2` is forced against the order `−2` of `℘` at `Λ`; the
orientation of the rectangle drops out, since the boundary integral is `0` under either orientation
(row "Rectangle boundary orientation"). The value `2` is the same for every `c`, and that constant
is the content: sub-rung 8 reads it as "at most two classes of `c`-points, counted with order".
-/

@[expose] public noncomputable section

open Complex Set Filter Topology MeromorphicOn

open scoped Real Interval

namespace HodgeLadder

/-- `℘ − c` has order `−2` at every lattice point. -/
theorem meromorphicOrderAt_weierstrassP_sub_of_mem (L : PeriodPair) (c : ℂ) {l : ℂ}
    (hl : l ∈ L.lattice) : meromorphicOrderAt (fun p ↦ L.weierstrassP p - c) l = -2 := by
  have h1 : (fun z => L.weierstrassP z - c) = L.weierstrassP + fun _ => -c := by
    funext z; simp [sub_eq_add_neg]
  rw [h1, meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _),
    L.order_weierstrassP l hl]
  rw [L.order_weierstrassP l hl, meromorphicOrderAt_const]
  split_ifs <;> decide

/-- `℘ − c` has finite order at every point. -/
theorem meromorphicOrderAt_weierstrassP_sub_ne_top (L : PeriodPair) (c : ℂ) (u : ℂ) :
    meromorphicOrderAt (fun p ↦ L.weierstrassP p - c) u ≠ ⊤ := by
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
  refine hf.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨0, ?_⟩ u
  rw [meromorphicOrderAt_weierstrassP_sub_of_mem L c L.lattice.zero_mem]
  decide

/-- The zeros of `℘ − c` form a countable set. -/
theorem countable_weierstrassP_eq (L : PeriodPair) (c : ℂ) :
    {z | L.weierstrassP z = c}.Countable := by
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
  have hne := (hf.meromorphicOn (s := univ)).eventually_codiscreteWithin_apply_ne_zero
    (fun x _ ↦ meromorphicOrderAt_weierstrassP_sub_ne_top L c x)
  have hc : {z | L.weierstrassP z = c}ᶜ ∈ codiscreteWithin univ := by
    filter_upwards [hne] with x hx
    exact fun h ↦ hx (sub_eq_zero.2 h)
  have hd := isDiscrete_of_codiscreteWithin hc
  simpa using (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd

/-- The divisor of `℘ − c` is `−2` at every lattice point. -/
theorem divisor_weierstrassP_sub_of_mem (L : PeriodPair) (c : ℂ) {l : ℂ} (hl : l ∈ L.lattice) :
    divisor (fun p ↦ L.weierstrassP p - c) univ l = -2 := by
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
  rw [divisor_apply (hf.meromorphicOn) (mem_univ _),
    meromorphicOrderAt_weierstrassP_sub_of_mem L c hl]
  rfl

/-- Off the lattice, the divisor of `℘ − c` is nonzero exactly at the `c`-points. -/
theorem divisor_weierstrassP_sub_ne_zero_iff (L : PeriodPair) (c : ℂ) {u : ℂ}
    (hu : u ∉ L.lattice) :
    divisor (fun p ↦ L.weierstrassP p - c) univ u ≠ 0 ↔ L.weierstrassP u = c := by
  have hf : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
  have ha : AnalyticAt ℂ (fun p ↦ L.weierstrassP p - c) u :=
    (L.analyticOnNhd_weierstrassP u hu).sub analyticAt_const
  have htop := meromorphicOrderAt_weierstrassP_sub_ne_top L c u
  rw [divisor_apply (hf.meromorphicOn) (mem_univ _)]
  rw [ha.meromorphicOrderAt_eq] at htop ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℕ, analyticOrderAt (fun p ↦ L.weierstrassP p - c) u = n := by
    cases h : analyticOrderAt (fun p ↦ L.weierstrassP p - c) u with
    | top => simp [h] at htop
    | coe n => exact ⟨n, rfl⟩
  have h0 : analyticOrderAt (fun p ↦ L.weierstrassP p - c) u = 0 ↔ L.weierstrassP u ≠ c := by
    rw [analyticOrderAt_eq_zero, sub_ne_zero]
    simp [ha]
  rw [hn] at h0 ⊢
  simp only [ENat.map_natCast, WithTop.untop₀_coe, ne_eq, Int.natCast_eq_zero]
  rw [← not_iff_not, not_not]
  exact_mod_cast h0

/-- `logDeriv (℘ − c)` is invariant under translation by a lattice point. -/
theorem logDeriv_weierstrassP_sub_add_coe (L : PeriodPair) (c : ℂ) (p : ℂ) (l : L.lattice) :
    logDeriv (fun p ↦ L.weierstrassP p - c) (p + l) =
      logDeriv (fun p ↦ L.weierstrassP p - c) p := by
  have hfun : (fun q ↦ L.weierstrassP (q + l) - c) = fun q ↦ L.weierstrassP q - c := by
    funext q; rw [L.weierstrassP_add_coe]
  simp only [logDeriv_apply]
  rw [← deriv_comp_add_const, hfun, L.weierstrassP_add_coe]

/-- Rung `weierstrass-order-sum`. For a period pair with `ω₁ = 1` and `Im ω₂ > 0` and any
`c : ℂ`, some finite set `F` of `c`-points of `℘` off `Λ` meets every class of `c`-points modulo `Λ`
exactly once, and the orders of `℘ − c` over `F` add up to `2` (zeros counted positively,
Mathlib's `MeromorphicOn.divisor`). -/
theorem weierstrassP_sub_order_sum (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) (c : ℂ) :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = c) ∧
      (∀ u ∈ F, ∀ v ∈ F, u - v ∈ L.lattice → u = v) ∧
      (∀ z ∉ L.lattice, L.weierstrassP z = c → ∃ u ∈ F, z - u ∈ L.lattice) ∧
      ∑ u ∈ F, divisor (fun p ↦ L.weierstrassP p - c) univ u = 2 := by
  classical
  set f : ℂ → ℂ := fun p ↦ L.weierstrassP p - c with hfdef
  have hf : Meromorphic f := by fun_prop
  set S : Set ℂ := (L.lattice : Set ℂ) ∪ {z | z ∉ L.lattice ∧ L.weierstrassP z = c} with hSdef
  have hS : S.Countable :=
    (Period.lattice_countable L).union
      ((countable_weierstrassP_eq L c).mono fun z hz ↦ hz.2)
  have hinv : ∀ s ∈ S, ∀ l ∈ L.lattice, s + l ∈ S := by
    rintro s (hs | ⟨hs, hsc⟩) l hl
    · exact Or.inl (add_mem hs hl)
    · refine Or.inr ⟨fun h ↦ hs ?_, ?_⟩
      · simpa using sub_mem h hl
      · have := L.weierstrassP_add_coe s ⟨l, hl⟩
        simpa [hsc] using this
  obtain ⟨a, ha, -⟩ := Period.exists_fundamental_rect L h₁ h₂ hS
  set R : Set ℂ := Ioo a.re (a.re + 1) ×ℂ Ioo a.im (a.im + L.ω₂.im) with hRdef
  set w : ℂ := a + 1 + L.ω₂.im * I with hwdef
  have hwre : w.re = a.re + 1 := by simp [w]
  have hwim : w.im = a.im + L.ω₂.im := by simp [w]
  have hbd : ∀ p ∈ [[a.re, w.re]] ×ℂ [[a.im, w.im]] \ (Ioo a.re w.re ×ℂ Ioo a.im w.im),
      AnalyticAt ℂ f p ∧ f p ≠ 0 := by
    rw [hwre, hwim]
    intro p hp
    have hpS := ha p hp 0 L.lattice.zero_mem
    rw [add_zero] at hpS
    have hpΛ : p ∉ L.lattice := fun h ↦ hpS (Or.inl h)
    have hpc : L.weierstrassP p ≠ c := fun h ↦ hpS (Or.inr ⟨hpΛ, h⟩)
    exact ⟨(L.analyticOnNhd_weierstrassP p hpΛ).sub analyticAt_const, sub_ne_zero.2 hpc⟩
  have hAP := Rect.rectIntegral_logDeriv_of_meromorphic hf hbd
  have hω₁ : (1 : ℂ) ∈ L.lattice := h₁ ▸ L.ω₁_mem_lattice
  have hper : Rect.rectIntegral (logDeriv f) a w = 0 :=
    Rect.rectIntegral_eq_zero_of_periodic (τ := L.ω₂)
      (fun p ↦ logDeriv_weierstrassP_sub_add_coe L c p ⟨1, hω₁⟩)
      (fun p ↦ logDeriv_weierstrassP_sub_add_coe L c p ⟨L.ω₂, L.ω₂_mem_lattice⟩) a
  rw [hper, hwre, hwim] at hAP
  have hsum0 : ∑ᶠ u ∈ R, ((divisor f univ u : ℤ) : ℂ) = 0 := by
    have h2πI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact (mul_eq_zero.1 hAP.symm).resolve_left h2πI
  set D := divisor f univ with hDdef
  -- finiteness of the support of D over R
  set r : ℝ := |w.re - a.re| + |w.im - a.im| + 1
  have hRsub : R ⊆ Metric.closedBall a r := by
    intro p hp
    apply Metric.ball_subset_closedBall
    apply Rect.rect_subset_ball a w
    rw [mem_reProdIm] at hp ⊢
    rw [hwre, hwim, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
    exact ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩
  have hfin : (R ∩ Function.support D).Finite := by
    refine (hf.meromorphicOn.divisor_support_finite_of_subset (isCompact_closedBall a r)
      subset_rfl).subset ?_
    rintro u ⟨huR, hu⟩
    rw [Function.mem_support] at hu ⊢
    rw [divisor_apply hf.meromorphicOn (hRsub huR)]
    rwa [hDdef, divisor_apply hf.meromorphicOn (mem_univ u)] at hu
  set T : Finset ℂ := hfin.toFinset with hTdef
  have hmemT : ∀ u, u ∈ T ↔ u ∈ R ∧ D u ≠ 0 := fun u ↦ by simp [T]
  have hT : ∑ u ∈ T, D u = 0 := by
    have h := finsum_mem_eq_sum_of_inter_support_eq (fun u ↦ ((D u : ℤ) : ℂ)) (s := R) (t := T)
      (by ext u; simp [hmemT])
    rw [h] at hsum0
    exact_mod_cast hsum0
  obtain ⟨l₀, hl₀, hl₀u⟩ :=
    Period.existsUnique_lattice_mem_Ioo L h₁ h₂ ha (Or.inl L.lattice.zero_mem)
  have hDl₀ : D l₀ = -2 := divisor_weierstrassP_sub_of_mem L c l₀.2
  have hfilt : T.filter (· ∈ L.lattice) = {(l₀ : ℂ)} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_singleton, hmemT]
    constructor
    · rintro ⟨⟨huR, -⟩, huΛ⟩
      exact congrArg Subtype.val (hl₀u ⟨u, huΛ⟩ huR)
    · rintro rfl
      exact ⟨⟨hl₀, by rw [hDl₀]; decide⟩, l₀.2⟩
  set F := T.filter (· ∉ L.lattice) with hFdef
  have hmemF : ∀ u, u ∈ F ↔ u ∈ R ∧ u ∉ L.lattice ∧ L.weierstrassP u = c := by
    intro u
    simp only [F, Finset.mem_filter, hmemT]
    constructor
    · rintro ⟨⟨huR, hu⟩, huΛ⟩
      exact ⟨huR, huΛ, (divisor_weierstrassP_sub_ne_zero_iff L c huΛ).1 hu⟩
    · rintro ⟨huR, huΛ, huc⟩
      exact ⟨⟨huR, (divisor_weierstrassP_sub_ne_zero_iff L c huΛ).2 huc⟩, huΛ⟩
  have hFS : ∀ u ∈ F, u ∈ S ∩ R := fun u hu ↦ by
    obtain ⟨huR, huΛ, huc⟩ := (hmemF u).1 hu
    exact ⟨Or.inr ⟨huΛ, huc⟩, huR⟩
  obtain ⟨hcover, hirr⟩ := Period.mem_Ioo_representatives L h₁ h₂ ha hinv
  refine ⟨F, fun u hu ↦ ((hmemF u).1 hu).2, fun u hu v hv huv ↦ hirr u (hFS u hu) v (hFS v hv) huv,
    fun z hz hzc ↦ ?_, ?_⟩
  · obtain ⟨u, ⟨huS, huR⟩, hzu⟩ := hcover z (Or.inr ⟨hz, hzc⟩)
    have huΛ : u ∉ L.lattice := fun h ↦ hz (by simpa using add_mem hzu h)
    have huc : L.weierstrassP u = c := by
      rcases huS with h | ⟨-, h⟩
      · exact absurd h huΛ
      · exact h
    exact ⟨u, (hmemF u).2 ⟨huR, huΛ, huc⟩, hzu⟩
  · have := Finset.sum_filter_add_sum_filter_not T (· ∈ L.lattice) D
    rw [hfilt, Finset.sum_singleton, hDl₀, hT] at this
    linarith

/-- At a `c`-point off the lattice the divisor of `℘ − c` is positive. -/
theorem divisor_weierstrassP_sub_pos (L : PeriodPair) (c : ℂ) {u : ℂ} (hu : u ∉ L.lattice)
    (hc : L.weierstrassP u = c) : 0 < divisor (fun p ↦ L.weierstrassP p - c) univ u := by
  have hf : AnalyticOnNhd ℂ (fun p ↦ L.weierstrassP p - c) (L.lattice : Set ℂ)ᶜ :=
    fun x hx ↦ (L.analyticOnNhd_weierstrassP x hx).sub analyticAt_const
  have hnn : 0 ≤ divisor (fun p ↦ L.weierstrassP p - c) univ u := by
    have hm : Meromorphic (fun p ↦ L.weierstrassP p - c) := by fun_prop
    have := hf.divisor_nonneg u
    rw [divisor_apply hf.meromorphicOn (show u ∈ (L.lattice : Set ℂ)ᶜ from hu)] at this
    rw [divisor_apply hm.meromorphicOn (mem_univ u)]
    exact this
  exact lt_of_le_of_ne hnn (Ne.symm ((divisor_weierstrassP_sub_ne_zero_iff L c hu).2 hc))

/-- Corollary of `weierstrassP_sub_order_sum`: the set `F` has one or two elements, since every
term of the sum is at least `1`. -/
theorem weierstrassP_sub_order_sum_card (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im)
    (c : ℂ) :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = c) ∧
      (∀ u ∈ F, ∀ v ∈ F, u - v ∈ L.lattice → u = v) ∧
      (∀ z ∉ L.lattice, L.weierstrassP z = c → ∃ u ∈ F, z - u ∈ L.lattice) ∧
      ∑ u ∈ F, divisor (fun p ↦ L.weierstrassP p - c) univ u = 2 ∧ 1 ≤ F.card ∧ F.card ≤ 2 := by
  obtain ⟨F, hF, hirr, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ c
  refine ⟨F, hF, hirr, hcov, hsum, ?_, ?_⟩
  · rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    rintro rfl
    simp at hsum
  · have h : ∑ u ∈ F, (1 : ℤ) ≤ ∑ u ∈ F, divisor (fun p ↦ L.weierstrassP p - c) univ u :=
      Finset.sum_le_sum fun u hu ↦ divisor_weierstrassP_sub_pos L c (hF u hu).1 (hF u hu).2
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h

/-- Test at the Gaussian pair `(1, i)` and `c = 0`: the theorem gives one or two classes of zeros
of `℘` off `ℤ[i]`, with total order `2`. The junk value `℘ = 0` on the lattice is excluded by the
first clause. -/
theorem gaussianPair_order_sum_zero :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ Period.gaussianPair.lattice ∧
        Period.gaussianPair.weierstrassP u = 0) ∧
      ∑ u ∈ F, divisor (fun p ↦ Period.gaussianPair.weierstrassP p - 0) univ u = 2 ∧
      1 ≤ F.card ∧ F.card ≤ 2 := by
  obtain ⟨F, hF, -, -, hsum, h1, h2⟩ :=
    weierstrassP_sub_order_sum_card Period.gaussianPair rfl (by simp [Period.gaussianPair]) 0
  exact ⟨F, hF, hsum, h1, h2⟩

/-- If the integers `D u ≥ 1` over `F` sum to `2`, then for `x ∈ F`,
`D x + #(F.erase x) ≤ 2`. -/
theorem add_card_erase_le_of_sum_eq_two {F : Finset ℂ} {D : ℂ → ℤ} (hpos : ∀ u ∈ F, 1 ≤ D u)
    (hsum : ∑ u ∈ F, D u = 2) {x : ℂ} (hx : x ∈ F) : D x + ((F.erase x).card : ℤ) ≤ 2 := by
  rw [← hsum, ← Finset.add_sum_erase F D hx]
  have := Finset.card_nsmul_le_sum (F.erase x) D 1
    (fun y hy ↦ hpos y (Finset.mem_of_mem_erase hy))
  simp only [nsmul_eq_mul, mul_one] at this
  linarith

/-- Test: for `ω₁ = 1`, `Im ω₂ > 0` and `c = ℘(1/4)`, the points `1/4` and `−1/4` lie in distinct
classes, so the theorem forces two classes of simple `c`-points: `F.card = 2` and every divisor is
`1`. -/
theorem weierstrassP_sub_order_sum_quarter (L : PeriodPair) (h₁ : L.ω₁ = 1) (h₂ : 0 < L.ω₂.im) :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ L.lattice ∧ L.weierstrassP u = L.weierstrassP (1 / 4)) ∧
      F.card = 2 ∧
      ∀ u ∈ F, divisor (fun p ↦ L.weierstrassP p - L.weierstrassP (1 / 4)) univ u = 1 := by
  classical
  obtain ⟨F, hF, -, hcov, hsum⟩ := weierstrassP_sub_order_sum L h₁ h₂ (L.weierstrassP (1 / 4))
  have hpos : ∀ u ∈ F, 1 ≤ divisor (fun p ↦ L.weierstrassP p - L.weierstrassP (1 / 4)) univ u :=
    fun u hu ↦ divisor_weierstrassP_sub_pos L _ (hF u hu).1 (hF u hu).2
  have hq : ∀ q : ℚ, q.den ≠ 1 → (q : ℂ) ∉ L.lattice := fun q hq h ↦ hq
    ((L.mul_ω₁_add_mul_ω₂_mem_lattice (α := q) (β := 0)).1 (by simpa [h₁] using h)).1
  have hw : (1 / 4 : ℂ) ∉ L.lattice := by simpa using hq (1 / 4) (by simp)
  have hmw : -(1 / 4 : ℂ) ∉ L.lattice := fun h ↦ hw (by simpa using neg_mem h)
  obtain ⟨u, huF, hwu⟩ := hcov _ hw rfl
  obtain ⟨u', hu'F, hwu'⟩ := hcov _ hmw (by rw [L.weierstrassP_neg])
  have huu' : u ≠ u' := by
    rintro rfl
    have h := sub_mem hwu hwu'
    exact hq (1 / 2) (by simp) (by convert h using 1; push_cast; ring)
  have h2 : 2 ≤ F.card := Finset.one_lt_card.2 ⟨u, huF, u', hu'F, huu'⟩
  have hle := add_card_erase_le_of_sum_eq_two hpos hsum huF
  have hc : (F.erase u).card = F.card - 1 := Finset.card_erase_of_mem huF
  have hpu := hpos u huF
  refine ⟨F, hF, by omega, fun x hx ↦ ?_⟩
  have hlex := add_card_erase_le_of_sum_eq_two hpos hsum hx
  have hcx : (F.erase x).card = F.card - 1 := Finset.card_erase_of_mem hx
  have := hpos x hx
  omega

/-- The same test at the Gaussian pair `(1, i)`. -/
theorem gaussianPair_order_sum_quarter :
    ∃ F : Finset ℂ, (∀ u ∈ F, u ∉ Period.gaussianPair.lattice ∧
        Period.gaussianPair.weierstrassP u = Period.gaussianPair.weierstrassP (1 / 4)) ∧
      F.card = 2 ∧ ∀ u ∈ F, divisor (fun p ↦ Period.gaussianPair.weierstrassP p -
        Period.gaussianPair.weierstrassP (1 / 4)) univ u = 1 :=
  weierstrassP_sub_order_sum_quarter Period.gaussianPair rfl (by simp [Period.gaussianPair])

end HodgeLadder
