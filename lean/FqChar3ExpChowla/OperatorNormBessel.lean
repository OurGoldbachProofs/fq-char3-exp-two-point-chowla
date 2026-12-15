module

public import FqChar3ExpChowla.Basic

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace FqChar3ExpChowla

noncomputable section

/-- Weighted finite Cauchy–Schwarz inequality `(∑ a_s x_s)² ≤ (∑ a_s)(∑ a_s x_s²)` for `a_s ≥ 0`. -/
private theorem weighted_sum_sq_le {ι : Type*} (S : Finset ι) (a x : ι → ℝ)
    (ha : ∀ s ∈ S, 0 ≤ a s) :
    (S.sum (fun s => a s * x s)) ^ 2 ≤
      (S.sum a) * (S.sum (fun s => a s * (x s) ^ 2)) := by
  have hnonneg : 0 ≤ S.sum (fun s => S.sum (fun t => a s * a t * (x s - x t) ^ 2)) :=
    Finset.sum_nonneg (fun s hs =>
      Finset.sum_nonneg (fun t ht =>
        mul_nonneg (mul_nonneg (ha s hs) (ha t ht)) (sq_nonneg _)))
  have hexpand : S.sum (fun s => S.sum (fun t => a s * a t * (x s - x t) ^ 2)) =
      2 * ((S.sum a) * (S.sum (fun s => a s * (x s) ^ 2)) -
        (S.sum (fun s => a s * x s)) ^ 2) := by
    have hinner : ∀ s : ι,
        S.sum (fun t => a s * a t * (x s - x t) ^ 2) =
          (a s * (x s) ^ 2) * S.sum a -
          2 * (a s * x s) * S.sum (fun t => a t * x t) +
          a s * S.sum (fun t => a t * (x t) ^ 2) := by
      intro s
      have hrew : ∀ t : ι,
          a s * a t * (x s - x t) ^ 2 =
            (a s * (x s) ^ 2) * a t - (2 * (a s * x s)) * (a t * x t) +
            a s * (a t * (x t) ^ 2) := fun _ => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : S.sum (fun s => a s * (x s) ^ 2 * S.sum a) =
        S.sum (fun s => a s * (x s) ^ 2) * S.sum a := (Finset.sum_mul _ _ _).symm
    have h2 : S.sum (fun s => 2 * (a s * x s) * S.sum (fun t => a t * x t)) =
        2 * (S.sum (fun s => a s * x s)) ^ 2 := by
      calc S.sum (fun s => 2 * (a s * x s) * S.sum (fun t => a t * x t))
          = S.sum (fun s => (a s * x s) * (2 * S.sum (fun t => a t * x t))) := by
              refine Finset.sum_congr rfl (fun _ _ => by ring)
        _ = S.sum (fun s => a s * x s) * (2 * S.sum (fun t => a t * x t)) :=
              (Finset.sum_mul _ _ _).symm
        _ = 2 * (S.sum (fun s => a s * x s)) ^ 2 := by ring
    have h3 : S.sum (fun s => a s * S.sum (fun t => a t * (x t) ^ 2)) =
        S.sum a * S.sum (fun t => a t * (x t) ^ 2) := (Finset.sum_mul _ _ _).symm
    rw [h1, h2, h3]
    ring
  linarith

/-- Unweighted finite Cauchy–Schwarz `(∑ x_s y_s)² ≤ (∑ x_s²)(∑ y_s²)`. -/
private theorem sum_mul_sq_le {ι : Type*} (S : Finset ι) (x y : ι → ℝ) :
    (S.sum (fun s => x s * y s)) ^ 2 ≤
      (S.sum (fun s => (x s) ^ 2)) * (S.sum (fun s => (y s) ^ 2)) := by
  have hnonneg : 0 ≤ S.sum (fun s => S.sum (fun t => (x s * y t - x t * y s) ^ 2)) :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexpand : S.sum (fun s => S.sum (fun t => (x s * y t - x t * y s) ^ 2)) =
      2 * ((S.sum (fun s => (x s) ^ 2)) * (S.sum (fun s => (y s) ^ 2)) -
        (S.sum (fun s => x s * y s)) ^ 2) := by
    have hinner : ∀ s : ι,
        S.sum (fun t => (x s * y t - x t * y s) ^ 2) =
          (x s) ^ 2 * S.sum (fun t => (y t) ^ 2) -
          (2 * (x s * y s)) * S.sum (fun t => x t * y t) +
          (y s) ^ 2 * S.sum (fun t => (x t) ^ 2) := by
      intro s
      have hrew : ∀ t : ι,
          (x s * y t - x t * y s) ^ 2 =
            (x s) ^ 2 * (y t) ^ 2 - (2 * (x s * y s)) * (x t * y t) +
            (y s) ^ 2 * (x t) ^ 2 := fun _ => by ring
      simp_rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmid : S.sum (fun s => 2 * (x s * y s)) = 2 * S.sum (fun s => x s * y s) :=
      (Finset.mul_sum _ _ _).symm
    rw [hmid]
    ring
  linarith

/-- Lemma 5.3(a): Complex Schur `2 → 2` matrix norm test and retained stratum exponent bound. -/
theorem complex_schur_and_retained_exponent :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℂ) (R₁ R₂ : ℝ),
      0 ≤ R₁ → 0 ≤ R₂ →
      (∀ r : Fin m, (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖) ≤ R₁) →
      (∀ s : Fin n, (Finset.univ : Finset (Fin m)).sum (fun r => ‖A r s‖) ≤ R₂) →
      ∀ v : Fin n → ℂ,
        (Finset.univ : Finset (Fin m)).sum
          (fun r => ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2) ≤
        R₁ * R₂ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖v s‖ ^ 2)) ∧
    (∀ (l I_max : ℕ) (δ' η : ℝ),
      0 < δ' → δ' < 1 → 0 ≤ η →
      (1 + δ') * η ≤ δ' / 2 →
      (I_max : ℝ) ≤ η * (l : ℝ) →
      ∀ i ∈ Finset.range (I_max + 1),
        2 * (i : ℝ) + (1 - δ') * ((l : ℝ) - (i : ℝ)) ≤ (1 - δ' / 2) * (l : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro m n A R₁ R₂ hR₁ _ hrow hcol v
    have hrow_sq : ∀ r : Fin m,
        ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2 ≤
          R₁ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖ ^ 2) := by
      intro r
      have htri : ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ≤
          (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖) := by
        calc ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖
            ≤ (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s * v s‖) := norm_sum_le _ _
          _ = (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖) := by
              simp_rw [norm_mul]
      have hsq1 : ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2 ≤
          ((Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := weighted_sum_sq_le (Finset.univ : Finset (Fin n))
        (fun s => ‖A r s‖) (fun s => ‖v s‖) (fun s _ => norm_nonneg _)
      have hsum_v_nonneg :
          0 ≤ (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖ ^ 2) :=
        Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
      exact hsq1.trans (hcs.trans (mul_le_mul_of_nonneg_right (hrow r) hsum_v_nonneg))
    calc (Finset.univ : Finset (Fin m)).sum
          (fun r => ‖(Finset.univ : Finset (Fin n)).sum (fun s => A r s * v s)‖ ^ 2)
        ≤ (Finset.univ : Finset (Fin m)).sum
          (fun r => R₁ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖ ^ 2)) :=
            Finset.sum_le_sum (fun r _ => hrow_sq r)
      _ = R₁ * (Finset.univ : Finset (Fin m)).sum
          (fun r => (Finset.univ : Finset (Fin n)).sum (fun s => ‖A r s‖ * ‖v s‖ ^ 2)) :=
            (Finset.mul_sum _ _ _).symm
      _ = R₁ * (Finset.univ : Finset (Fin n)).sum
          (fun s => ((Finset.univ : Finset (Fin m)).sum (fun r => ‖A r s‖)) * ‖v s‖ ^ 2) := by
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl (fun s _ => (Finset.sum_mul _ _ _).symm)
      _ ≤ R₁ * (Finset.univ : Finset (Fin n)).sum (fun s => R₂ * ‖v s‖ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hR₁
            refine Finset.sum_le_sum (fun s _ =>
              mul_le_mul_of_nonneg_right (hcol s) (sq_nonneg _))
      _ = R₁ * R₂ * (Finset.univ : Finset (Fin n)).sum (fun s => ‖v s‖ ^ 2) := by
            rw [← Finset.mul_sum, mul_assoc]
  · intro l I_max δ' η hδ0 _ _ hηl hImax i hi
    have hi_le : (i : ℝ) ≤ (I_max : ℝ) := by
      exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hil : (i : ℝ) ≤ η * (l : ℝ) := hi_le.trans hImax
    have hl0 : 0 ≤ (l : ℝ) := Nat.cast_nonneg l
    nlinarith

/-- Lemma 5.3(b): Almost-orthogonal Gram quadratic bound and dual normalized Bessel inequality. -/
theorem almost_orthogonal_gram_and_bessel_bounds
    (N_pts K : ℕ) (u : Fin K → Fin N_pts → ℂ) (v : Fin N_pts → ℂ)
    (z : Fin K → ℂ) (ε_off : ℝ)
    (hN : 1 ≤ N_pts) (hK : 1 ≤ K) (hε : 0 ≤ ε_off) :
    let ip : (Fin N_pts → ℂ) → (Fin N_pts → ℂ) → ℂ :=
      fun f g => ((N_pts : ℂ)⁻¹) *
        (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (f x) * g x)
    let normSq : (Fin N_pts → ℂ) → ℝ :=
      fun f => ((N_pts : ℝ)⁻¹) *
        (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖f x‖ ^ 2)
    (∀ j : Fin K, normSq (u j) ≤ 1) →
    (∀ i j : Fin K, i ≠ j → ‖ip (u i) (u j)‖ ≤ ε_off) →
    normSq (fun x => (Finset.univ : Finset (Fin K)).sum (fun j => z j * u j x)) ≤
      (1 + ((K : ℝ) - 1) * ε_off) *
        (Finset.univ : Finset (Fin K)).sum (fun j => ‖z j‖ ^ 2) ∧
    ((K : ℝ)⁻¹) * (Finset.univ : Finset (Fin K)).sum (fun j => ‖ip v (u j)‖ ^ 2) ≤
      (((K : ℝ)⁻¹) + ε_off) * normSq v := by
  intro ip normSq hu_norm hu_off
  have hNpos : (0 : ℝ) < (N_pts : ℝ) := by exact_mod_cast (by omega : 0 < N_pts)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hgram : ∀ w : Fin K → ℂ,
      normSq (fun x => (Finset.univ : Finset (Fin K)).sum (fun j => w j * u j x)) ≤
        (1 + ((K : ℝ) - 1) * ε_off) *
          (Finset.univ : Finset (Fin K)).sum (fun j => ‖w j‖ ^ 2) := by
    intro w
    have hpt : ∀ x : Fin N_pts,
        ‖(Finset.univ : Finset (Fin K)).sum (fun j => w j * u j x)‖ ^ 2 =
          (Finset.univ : Finset (Fin K)).sum (fun i =>
            (Finset.univ : Finset (Fin K)).sum (fun j =>
              (starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)).re)) := by
      intro x
      let Sx : ℂ := (Finset.univ : Finset (Fin K)).sum (fun j => w j * u j x)
      have hre : ‖Sx‖ ^ 2 = (starRingEnd ℂ Sx * Sx).re := by
        rw [RCLike.norm_sq_eq_def]; simp
      rw [hre]
      dsimp only [Sx]
      rw [map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, map_mul]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact congrArg Complex.re (by ring)
    dsimp only [normSq]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hswap :
        (Finset.univ : Finset (Fin K)).sum (fun i =>
          (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
            (Finset.univ : Finset (Fin K)).sum (fun j =>
              (starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)).re))) =
        (Finset.univ : Finset (Fin K)).sum (fun i =>
          (Finset.univ : Finset (Fin K)).sum (fun j =>
            (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
              (starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)).re))) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap, Finset.mul_sum]
    have hmul_j : ∀ i : Fin K,
        (N_pts : ℝ)⁻¹ * (Finset.univ : Finset (Fin K)).sum (fun j =>
          (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
            (starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)).re)) =
        (Finset.univ : Finset (Fin K)).sum (fun j =>
          (N_pts : ℝ)⁻¹ * (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
            (starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)).re)) :=
      fun _ => Finset.mul_sum _ _ _
    simp_rw [hmul_j]
    have hpair : ∀ i j : Fin K,
        (N_pts : ℝ)⁻¹ * (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
          (starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)).re) =
        (starRingEnd ℂ (w i) * w j * ip (u i) (u j)).re := by
      intro i j
      dsimp only [ip]
      have hcast : ((N_pts : ℂ)⁻¹) = (((N_pts : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast]
      have hmul_sum :
          starRingEnd ℂ (w i) * w j *
            ((((N_pts : ℝ)⁻¹ : ℝ) : ℂ) *
              (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (u i x) * u j x)) =
          (((N_pts : ℝ)⁻¹ : ℝ) : ℂ) *
            (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
              starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)) := by
        calc starRingEnd ℂ (w i) * w j *
              ((((N_pts : ℝ)⁻¹ : ℝ) : ℂ) *
                (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (u i x) * u j x))
            = (((N_pts : ℝ)⁻¹ : ℝ) : ℂ) *
              ((starRingEnd ℂ (w i) * w j) *
                (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (u i x) * u j x)) := by
              ring
          _ = (((N_pts : ℝ)⁻¹ : ℝ) : ℂ) *
              (Finset.univ : Finset (Fin N_pts)).sum (fun x =>
                starRingEnd ℂ (w i) * w j * (starRingEnd ℂ (u i x) * u j x)) := by
              rw [Finset.mul_sum]
      rw [hmul_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.re_sum]
    simp_rw [hpair]
    have hterm_le : ∀ i j : Fin K,
        (starRingEnd ℂ (w i) * w j * ip (u i) (u j)).re ≤
          if i = j then ‖w i‖ ^ 2 else ε_off * ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl, ← hpair i i]
        have hdiag_pt : ∀ x : Fin N_pts,
            (starRingEnd ℂ (w i) * w i * (starRingEnd ℂ (u i x) * u i x)).re =
              ‖w i‖ ^ 2 * ‖u i x‖ ^ 2 := by
          intro x
          have hmul_re :
              starRingEnd ℂ (w i) * w i * (starRingEnd ℂ (u i x) * u i x) =
              (((‖w i‖ ^ 2 : ℝ) : ℂ) * ((‖u i x‖ ^ 2 : ℝ) : ℂ)) := by
            rw [RCLike.conj_mul (w i), RCLike.conj_mul (u i x)]; push_cast; rfl
          rw [hmul_re, ← Complex.ofReal_mul, Complex.ofReal_re]
        simp_rw [hdiag_pt, ← Finset.mul_sum]
        calc (N_pts : ℝ)⁻¹ * (‖w i‖ ^ 2 *
              (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖u i x‖ ^ 2))
            = ‖w i‖ ^ 2 * normSq (u i) := by dsimp [normSq]; ring
          _ ≤ ‖w i‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (hu_norm i) (sq_nonneg _)
          _ = ‖w i‖ ^ 2 := mul_one _
      · rw [ite_eq_right hij]
        calc (starRingEnd ℂ (w i) * w j * ip (u i) (u j)).re
            ≤ ‖starRingEnd ℂ (w i) * w j * ip (u i) (u j)‖ := Complex.re_le_norm _
          _ = (‖w i‖ * ‖w j‖) * ‖ip (u i) (u j)‖ := by
              rw [norm_mul, norm_mul, RCLike.norm_conj]
          _ ≤ (‖w i‖ * ‖w j‖) * ε_off :=
              mul_le_mul_of_nonneg_left (hu_off i j hij) (by positivity)
          _ ≤ ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) * ε_off := by
              refine mul_le_mul_of_nonneg_right ?_ hε
              have hsq : 0 ≤ (‖w i‖ - ‖w j‖) ^ 2 := sq_nonneg _
              linarith
          _ = ε_off * ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) := by ring
    calc (Finset.univ : Finset (Fin K)).sum (fun i =>
          (Finset.univ : Finset (Fin K)).sum (fun j =>
            (starRingEnd ℂ (w i) * w j * ip (u i) (u j)).re))
        ≤ (Finset.univ : Finset (Fin K)).sum (fun i =>
          (Finset.univ : Finset (Fin K)).sum (fun j =>
            if i = j then ‖w i‖ ^ 2 else ε_off * ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2))) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm_le i j))
      _ = (1 + ((K : ℝ) - 1) * ε_off) *
          (Finset.univ : Finset (Fin K)).sum (fun j => ‖w j‖ ^ 2) := by
          have hrow_eval : ∀ i : Fin K,
              (Finset.univ : Finset (Fin K)).sum (fun j =>
                if i = j then ‖w i‖ ^ 2 else ε_off * ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2)) =
              (1 - ε_off) * ‖w i‖ ^ 2 +
                (ε_off / 2) * ((K : ℝ) * ‖w i‖ ^ 2 +
                  (Finset.univ : Finset (Fin K)).sum (fun j => ‖w j‖ ^ 2)) := by
            intro i
            have hpoint : ∀ j : Fin K,
                (if i = j then ‖w i‖ ^ 2 else ε_off * ((‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2)) =
                (if j = i then (1 - ε_off) * ‖w i‖ ^ 2 else 0) +
                ((ε_off / 2) * ‖w i‖ ^ 2 + (ε_off / 2) * ‖w j‖ ^ 2) := by
              intro j
              by_cases hji : j = i
              · subst hji; simp; ring
              · have hij : i ≠ j := fun h => hji h.symm
                rw [ite_eq_right hij, ite_eq_right hji]; ring
            simp_rw [hpoint, Finset.sum_add_distrib]
            have hite : (Finset.univ : Finset (Fin K)).sum
                (fun j => if j = i then (1 - ε_off) * ‖w i‖ ^ 2 else 0) =
                (1 - ε_off) * ‖w i‖ ^ 2 := by simp
            have hconst : (Finset.univ : Finset (Fin K)).sum
                (fun _ : Fin K => (ε_off / 2) * ‖w i‖ ^ 2) =
                (K : ℝ) * ((ε_off / 2) * ‖w i‖ ^ 2) := by simp
            rw [hite, hconst, ← Finset.mul_sum]
            ring
          simp_rw [hrow_eval, Finset.sum_add_distrib, ← Finset.mul_sum]
          have hconst2 : (Finset.univ : Finset (Fin K)).sum
              (fun _ : Fin K => (Finset.univ : Finset (Fin K)).sum (fun j => ‖w j‖ ^ 2)) =
              (K : ℝ) * (Finset.univ : Finset (Fin K)).sum (fun j => ‖w j‖ ^ 2) := by simp
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hconst2]
          ring
  refine ⟨hgram z, ?_⟩
  let w : Fin K → ℂ := fun j => starRingEnd ℂ (ip v (u j))
  let S : ℝ := (Finset.univ : Finset (Fin K)).sum (fun j => ‖ip v (u j)‖ ^ 2)
  have hw_norm : ∀ j : Fin K, ‖w j‖ = ‖ip v (u j)‖ := fun j => RCLike.norm_conj _
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hv_nonneg : 0 ≤ normSq v := by
    dsimp only [normSq]
    exact mul_nonneg (inv_nonneg.mpr hNpos.le)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  by_cases hS0 : S = 0
  · dsimp only [S] at hS0
    rw [hS0, mul_zero]
    positivity
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    let U : Fin N_pts → ℂ := fun x => (Finset.univ : Finset (Fin K)).sum (fun j => w j * u j x)
    have hip_vU : ip v U = (S : ℂ) := by
      dsimp only [ip, U]
      have hinner_x : ∀ x : Fin N_pts,
          starRingEnd ℂ (v x) * (Finset.univ : Finset (Fin K)).sum (fun j => w j * u j x) =
          (Finset.univ : Finset (Fin K)).sum
            (fun j => starRingEnd ℂ (v x) * (w j * u j x)) :=
        fun x => Finset.mul_sum _ _ _
      simp_rw [hinner_x]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ j : Fin K,
          ((N_pts : ℂ)⁻¹) * (Finset.univ : Finset (Fin N_pts)).sum
            (fun x => starRingEnd ℂ (v x) * (w j * u j x)) =
          (‖ip v (u j)‖ ^ 2 : ℂ) := by
        intro j
        have hpull : (Finset.univ : Finset (Fin N_pts)).sum
            (fun x => starRingEnd ℂ (v x) * (w j * u j x)) =
            w j * (Finset.univ : Finset (Fin N_pts)).sum
              (fun x => starRingEnd ℂ (v x) * u j x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun _ _ => by ring)
        rw [hpull]
        calc ((N_pts : ℂ)⁻¹) *
              (w j * (Finset.univ : Finset (Fin N_pts)).sum
                (fun x => starRingEnd ℂ (v x) * u j x))
            = w j * ip v (u j) := by dsimp only [ip]; ring
          _ = starRingEnd ℂ (ip v (u j)) * ip v (u j) := rfl
          _ = (‖ip v (u j)‖ ^ 2 : ℂ) := RCLike.conj_mul (ip v (u j))
      simp_rw [hterm]
      dsimp only [S]
      push_cast
      rfl
    have hcs_ip : ‖ip v U‖ ^ 2 ≤ normSq v * normSq U := by
      dsimp only [ip, normSq]
      have htri : ‖((N_pts : ℂ)⁻¹) *
            (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (v x) * U x)‖ ≤
          (N_pts : ℝ)⁻¹ *
            (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖v x‖ * ‖U x‖) := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
        calc ‖(Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (v x) * U x)‖
            ≤ (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖starRingEnd ℂ (v x) * U x‖) :=
              norm_sum_le _ _
          _ = (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖v x‖ * ‖U x‖) := by
              refine Finset.sum_congr rfl (fun x _ => by rw [norm_mul, RCLike.norm_conj])
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := sum_mul_sq_le (Finset.univ : Finset (Fin N_pts))
        (fun x => ‖v x‖) (fun x => ‖U x‖)
      calc ‖((N_pts : ℂ)⁻¹) *
              (Finset.univ : Finset (Fin N_pts)).sum (fun x => starRingEnd ℂ (v x) * U x)‖ ^ 2
          ≤ ((N_pts : ℝ)⁻¹) ^ 2 *
              ((Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖v x‖ * ‖U x‖)) ^ 2 := by
            nlinarith [hsq1]
        _ ≤ ((N_pts : ℝ)⁻¹) ^ 2 *
              (((Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖v x‖ ^ 2)) *
               ((Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖U x‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        _ = ((N_pts : ℝ)⁻¹ * (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖v x‖ ^ 2)) *
            ((N_pts : ℝ)⁻¹ * (Finset.univ : Finset (Fin N_pts)).sum (fun x => ‖U x‖ ^ 2)) := by
            ring
    have hS_norm : ‖ip v U‖ = S := by
      rw [hip_vU, Complex.norm_real, Real.norm_of_nonneg hS_nonneg]
    have hU_bound : normSq U ≤ (1 + ((K : ℝ) - 1) * ε_off) * S := by
      simpa only [U, S, hw_norm] using hgram w
    have hS2 : S ^ 2 ≤ normSq v * ((1 + ((K : ℝ) - 1) * ε_off) * S) := by
      calc S ^ 2
          = ‖ip v U‖ ^ 2 := by rw [hS_norm]
        _ ≤ normSq v * normSq U := hcs_ip
        _ ≤ normSq v * ((1 + ((K : ℝ) - 1) * ε_off) * S) :=
            mul_le_mul_of_nonneg_left hU_bound hv_nonneg
    have hS1 : S ≤ (1 + ((K : ℝ) - 1) * ε_off) * normSq v := by
      nlinarith [hS2, hSpos]
    have hdivK : (K : ℝ)⁻¹ * S ≤ ((K : ℝ)⁻¹ + (1 - (K : ℝ)⁻¹) * ε_off) * normSq v := by
      have hmul := mul_le_mul_of_nonneg_left hS1 (inv_nonneg.mpr hKpos.le)
      have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hKpos
      have heq : (K : ℝ)⁻¹ * ((1 + ((K : ℝ) - 1) * ε_off) * normSq v) =
          ((K : ℝ)⁻¹ + (1 - (K : ℝ)⁻¹) * ε_off) * normSq v := by
        field_simp [hK_ne]
      linarith
    have hK_inv_nonneg : 0 ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hKpos.le
    have hdrop : 0 ≤ (K : ℝ)⁻¹ * (ε_off * normSq v) :=
      mul_nonneg hK_inv_nonneg (mul_nonneg hε hv_nonneg)
    calc (K : ℝ)⁻¹ * S
        ≤ ((K : ℝ)⁻¹ + (1 - (K : ℝ)⁻¹) * ε_off) * normSq v := hdivK
      _ ≤ ((K : ℝ)⁻¹ + ε_off) * normSq v := by linarith

end
end FqChar3ExpChowla
