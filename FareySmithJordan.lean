/-
Copyright (c) 2026 Eric N. Coronel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Eric N. Coronel (ORCID: 0009-0003-3132-7882)
-/
import Mathlib

open Finset Real BigOperators ArithmeticFunction MeasureTheory

noncomputable section

namespace FareySmithJordan

local notation "μ" => ArithmeticFunction.moebius

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun ξ => ∑ i ∈ s, f i ξ) volume a b := by
  convert IntervalIntegrable.sum s hf using 1
  ext ξ
  simp

private lemma integral_finset_sum' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ ξ in a..b, ∑ i ∈ s, f i ξ = ∑ i ∈ s, ∫ ξ in a..b, f i ξ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]


/-- Conjunto de fases primitivas sobrevivientes Ω_n = {k ∈ {1..n} | gcd(k, n) = 1}. -/
def Omega (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun k => Nat.Coprime k n)

/-- Proyección horizontal de las fases sobrevivientes en el círculo unitario S¹. -/
def R (n : ℕ) : ℝ :=
  ∑ k ∈ Omega n, Real.cos (2 * π * (k : ℝ) / (n : ℝ))

/-- Función acumulada de Mertens B(N) = ∑_{n=1}^N μ(n). -/
def B (N : ℕ) : ℤ :=
  ∑ n ∈ Icc 1 N, (μ n : ℤ)

private lemma B_one : B 1 = 1 := by
  unfold B
  simp

private lemma B_two : B 2 = 0 := by
  unfold B
  have h12 : Icc 1 2 = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by norm_num),
      ArithmeticFunction.moebius_apply_one,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  norm_num

private lemma sum_divisors_moebius_int (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (μ d : ℤ) = if m = 1 then 1 else 0 := by
  have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f m)
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.one_apply] at h1
  rw [← h1, ArithmeticFunction.mul_apply,
      ← Nat.sum_divisorsAntidiagonal (f := fun d _ => (μ d : ℤ))]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy2 : y.2 ≠ 0 := by
    have hprod := (Nat.mem_divisorsAntidiagonal.mp hy).1
    intro h0; rw [h0, mul_zero] at hprod; omega
  simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, hy2]

/-- Criterio de primalidad en Ω_n: n > 1 es primo ↔ |Ω_n| = n - 1. -/
theorem primality_criterion_omega (n : ℕ) (hn : 1 < n) :
    Nat.Prime n ↔ (Omega n).card = n - 1 := by
  have hsub : Omega n = (Ico 1 n).filter (fun k => Nat.Coprime k n) := by
    ext k
    simp only [Omega, mem_filter, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hcop⟩
      refine ⟨⟨h1, lt_of_le_of_ne h2 ?_⟩, hcop⟩
      rintro rfl
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨⟨h1, h2⟩, hcop⟩
      exact ⟨⟨h1, le_of_lt h2⟩, hcop⟩
  rw [hsub]
  have hcard_eq :
      ((Ico 1 n).filter (fun k => Nat.Coprime k n)).card = n - 1 ↔
        ∀ k ∈ Ico 1 n, Nat.Coprime k n := by
    constructor
    · intro h
      have hfeq : (Ico 1 n).filter (fun k => Nat.Coprime k n) = Ico 1 n :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [h, Nat.card_Ico])
      exact Finset.filter_eq_self.mp hfeq
    · intro h
      rw [Finset.filter_eq_self.mpr h, Nat.card_Ico]
  rw [hcard_eq]
  constructor
  · intro hp k hk
    simp only [mem_Ico] at hk
    have hndvd : ¬ n ∣ k := Nat.not_dvd_of_pos_of_lt (by omega) hk.2
    exact (hp.coprime_iff_not_dvd.mpr hndvd).symm
  · intro h
    rw [Nat.prime_def_lt]
    refine ⟨by omega, fun m hm hmdvd => ?_⟩
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, zero_dvd_iff] at hmdvd
      omega
    have hcop : Nat.Coprime m n := h m (mem_Ico.mpr ⟨hm_pos, hm⟩)
    exact Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hmdvd)

private lemma sum_cos_Icc_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, Real.cos (2 * π * (k : ℝ) / (n : ℝ)) = if n = 1 then 1 else 0 := by
  have hshift :
      ∑ k ∈ Icc 1 n, Real.cos (2 * π * (k : ℝ) / (n : ℝ)) =
      ∑ k ∈ range n, Real.cos (2 * π * (k : ℝ) / (n : ℝ)) := by
    have hIcc : Icc 1 n = insert n (Ico 1 n) := by
      ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hrng : range n = insert 0 (Ico 1 n) := by
      ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
    have hn_not : n ∉ Ico 1 n := by simp
    have h0_not : 0 ∉ Ico 1 n := by simp
    rw [hIcc, hrng, Finset.sum_insert hn_not, Finset.sum_insert h0_not]
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcos_n : Real.cos (2 * π * (n : ℝ) / (n : ℝ)) = 1 := by
      rw [mul_div_cancel_right₀ _ hne, Real.cos_two_pi]
    have hcos_0 : Real.cos (2 * π * ((0 : ℕ) : ℝ) / (n : ℝ)) = 1 := by
      simp
    rw [hcos_n, hcos_0]
  rw [hshift]
  by_cases h1 : n = 1
  · subst h1; simp
  · rw [ite_eq_right h1]
    set ζ : ℂ := Complex.exp (2 * π * Complex.I / (n : ℂ))
    have hre :
        ∑ k ∈ range n, Real.cos (2 * π * (k : ℝ) / (n : ℝ)) =
        (∑ k ∈ range n, ζ ^ k).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpow : ζ ^ k = Complex.exp (((2 * π * (k : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [ζ]
        rw [← Complex.exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [hpow, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      ring
    rw [hre]
    have hζ_pow : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_natCast_mul]
      have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : (n : ℂ) * (2 * π * Complex.I / (n : ℂ)) = 2 * π * Complex.I := by
        field_simp [hne]
      rw [harg, Complex.exp_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨m, hm⟩
      have h2piI : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (1 / (n : ℂ)) = (m : ℂ) := by
        apply mul_right_cancel₀ h2piI
        calc
          (1 / (n : ℂ)) * (2 * π * Complex.I) = 2 * π * Complex.I / (n : ℂ) := by ring
          _ = (m : ℂ) * (2 * π * Complex.I) := hm
      have hreal : (1 / (n : ℝ)) = (m : ℝ) := by
        have := congr_arg Complex.re hdiv
        simpa using this
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
      have h0lt : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      have hlt1 : 1 / (n : ℝ) < 1 := (div_lt_one (by positivity)).mpr hn_gt1
      have hm_pos : 0 < m := by
        by_contra hle
        have : (m : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hle)
        linarith
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      linarith
    have hgeom : ∑ k ∈ range n, ζ ^ k = 0 := by
      have hmul := geom_sum_mul ζ n
      rw [hζ_pow, sub_self] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
    rw [hgeom, Complex.zero_re]

private lemma sum_divisors_R (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, R d = ∑ k ∈ Icc 1 n, Real.cos (2 * π * (k : ℝ) / (n : ℝ)) := by
  unfold R
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => Real.cos (2 * π * (p.2 : ℝ) / (p.1 : ℝ)))]
  refine Finset.sum_bij (fun p _ => p.2 * (n / p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, Nat.mem_divisors, Omega, mem_filter, mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hdvd, hn0⟩, ⟨⟨hj1, hjd⟩, _⟩⟩
    have hdiv_pos : 1 ≤ n / p.1 :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_dvd_of_pos hdvd (by omega))
    have hmul_eq : p.1 * (n / p.1) = n := Nat.mul_div_cancel' hdvd
    exact ⟨Nat.mul_pos (by omega) hdiv_pos,
      by calc p.2 * (n / p.1) ≤ p.1 * (n / p.1) := Nat.mul_le_mul_right _ hjd
          _ = n := hmul_eq⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases p₁ with ⟨d₁, j₁⟩
    rcases p₂ with ⟨d₂, j₂⟩
    simp only [mem_sigma, Nat.mem_divisors, Omega, mem_filter, mem_Icc] at hp₁ hp₂ heq
    rcases hp₁ with ⟨⟨hdvd₁, _⟩, ⟨⟨_, _⟩, hcop₁⟩⟩
    rcases hp₂ with ⟨⟨hdvd₂, _⟩, ⟨⟨_, _⟩, hcop₂⟩⟩
    have hg₁ : Nat.gcd (j₁ * (n / d₁)) n = n / d₁ := by
      calc Nat.gcd (j₁ * (n / d₁)) n
          = Nat.gcd (j₁ * (n / d₁)) (d₁ * (n / d₁)) := by rw [Nat.mul_div_cancel' hdvd₁]
        _ = Nat.gcd j₁ d₁ * (n / d₁) := Nat.gcd_mul_right j₁ (n / d₁) d₁
        _ = n / d₁ := by rw [hcop₁.gcd_eq_one, one_mul]
    have hg₂ : Nat.gcd (j₂ * (n / d₂)) n = n / d₂ := by
      calc Nat.gcd (j₂ * (n / d₂)) n
          = Nat.gcd (j₂ * (n / d₂)) (d₂ * (n / d₂)) := by rw [Nat.mul_div_cancel' hdvd₂]
        _ = Nat.gcd j₂ d₂ * (n / d₂) := Nat.gcd_mul_right j₂ (n / d₂) d₂
        _ = n / d₂ := by rw [hcop₂.gcd_eq_one, one_mul]
    have hq_eq : n / d₁ = n / d₂ := by rw [← hg₁, heq, hg₂]
    have hq_pos : 0 < n / d₁ :=
      Nat.div_pos (Nat.le_of_dvd (by omega) hdvd₁) (Nat.pos_of_dvd_of_pos hdvd₁ (by omega))
    have hd_eq : d₁ = d₂ := by
      have h1 := Nat.mul_div_cancel' hdvd₁
      have h2 := Nat.mul_div_cancel' hdvd₂
      rw [← hq_eq] at h2
      exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
    subst hd_eq
    have hj_eq : j₁ = j₂ := Nat.eq_of_mul_eq_mul_right hq_pos heq
    subst hj_eq
    rfl
  · intro k hk
    simp only [mem_Icc] at hk
    set g := Nat.gcd k n
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k (by omega)
    have hgdvd_n : g ∣ n := Nat.gcd_dvd_right k n
    have hgdvd_k : g ∣ k := Nat.gcd_dvd_left k n
    set d := n / g
    set j := k / g
    have hd_dvd : d ∣ n := Nat.div_dvd_of_dvd hgdvd_n
    have hnd : n / d = g := Nat.div_div_self hgdvd_n (by omega)
    refine ⟨⟨d, j⟩, ?_, ?_⟩
    · simp only [mem_sigma, Nat.mem_divisors, Omega, mem_filter, mem_Icc]
      refine ⟨⟨hd_dvd, by omega⟩, ⟨⟨?_, ?_⟩, Nat.coprime_div_gcd_div_gcd hg_pos⟩⟩
      · exact Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_k) hg_pos
      · exact Nat.div_le_div_right hk.2
    · simp only [hnd]
      exact Nat.div_mul_cancel hgdvd_k
  · intro p hp
    simp only [mem_sigma, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hdvd, hn0⟩, _⟩
    have hd0 : (p.1 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hdvd (by omega)))
    have hn0' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hmul : (p.1 : ℝ) * ((n / p.1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    congr 1
    field_simp [hd0, hn0']
    rw [← hmul]
    push_cast
    ring

/-- Identidad de Ramanujan-Kluyver: R(n) = μ(n) para todo n ≥ 1. -/
theorem ramanujan_projection_eq_moebius (n : ℕ) (hn : 1 ≤ n) :
    R n = (μ n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hR := (sum_divisors_R n hn).trans (sum_cos_Icc_eq n hn)
    have hμ : ∑ d ∈ n.divisors, (μ d : ℝ) = if n = 1 then 1 else 0 := by
      exact_mod_cast sum_divisors_moebius_int n hn
    have hEq : ∑ d ∈ n.divisors, R d = ∑ d ∈ n.divisors, (μ d : ℝ) := hR.trans hμ.symm
    have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hEq
    have hrest :
        ∑ d ∈ n.divisors.erase n, R d = ∑ d ∈ n.divisors.erase n, (μ d : ℝ) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      simp only [mem_erase, Nat.mem_divisors] at hd
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd.2.1 (by omega)
      have hd_lt : d < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd.2.1) hd.1
      exact ih d hd_lt hd_pos
    linarith

/-- Lema de Reflexión Horizontal: μ(4m) = 0 y μ(2m) = -μ(m) para m impar. -/
theorem reflection_moebius_four (m : ℕ) (_hm : 1 ≤ m) :
    μ (4 * m) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsf
  have h4 : 2 * 2 ∣ 4 * m := ⟨m, by ring⟩
  have h1 := Nat.isUnit_iff.mp (hsf 2 h4)
  omega

theorem reflection_moebius_two_odd (m : ℕ) (hm : Odd m) :
    μ (2 * m) = - μ m := by
  have hcop : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hm with ⟨k, rfl⟩
    omega)
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop]
  have h2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  rw [h2]
  ring

/-- Teorema de Reducción del 75%: B(N) depende solo de los impares en (N/2, N]. -/
theorem mertens_reduction_odd_octave (N : ℕ) :
    B N = ∑ m ∈ (Ioc (N / 2) N).filter Odd, (μ m : ℤ) := by
  induction N with
  | zero =>
    simp [B]
  | succ N ih =>
    have hB : B (N + 1) = B N + (μ (N + 1) : ℤ) := by
      unfold B
      exact Finset.sum_Icc_succ_top (by omega) (fun n => (μ n : ℤ))
    rw [hB, ih]
    by_cases hodd : Odd (N + 1)
    · have hset :
          (Ioc ((N + 1) / 2) (N + 1)).filter Odd =
            insert (N + 1) ((Ioc (N / 2) N).filter Odd) := by
        ext x
        simp only [mem_insert, mem_filter, mem_Ioc]
        rcases hodd with ⟨k, hk⟩
        constructor
        · rintro ⟨⟨h1, h2⟩, hx⟩
          by_cases hxeq : x = N + 1
          · exact Or.inl hxeq
          · exact Or.inr ⟨⟨by omega, by omega⟩, hx⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hx⟩)
          · exact ⟨⟨by omega, by omega⟩, ⟨k, hk⟩⟩
          · exact ⟨⟨by omega, by omega⟩, hx⟩
      have hnotmem : N + 1 ∉ (Ioc (N / 2) N).filter Odd := by
        simp only [mem_filter, mem_Ioc]
        omega
      rw [hset, Finset.sum_insert hnotmem]
      ring
    · rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by omega
      have hN1 : N + 1 = 2 * m := by omega
      by_cases hm_odd : Odd m
      · have hset :
            (Ioc (N / 2) N).filter Odd =
              insert m ((Ioc ((N + 1) / 2) (N + 1)).filter Odd) := by
          ext x
          simp only [mem_insert, mem_filter, mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hx⟩
            by_cases hxm : x = m
            · exact Or.inl hxm
            · exact Or.inr ⟨⟨by omega, by omega⟩, hx⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩)
            · exact ⟨⟨by omega, by omega⟩, hm_odd⟩
            · exact ⟨⟨by omega, by omega⟩, ⟨t, rfl⟩⟩
        have hnotmem : m ∉ (Ioc ((N + 1) / 2) (N + 1)).filter Odd := by
          simp only [mem_filter, mem_Ioc]
          omega
        rw [hset, Finset.sum_insert hnotmem, hN1, reflection_moebius_two_odd m hm_odd]
        ring
      · rcases Nat.not_odd_iff_even.mp hm_odd with ⟨r, hr⟩
        have hr_pos : 1 ≤ r := by omega
        have hN4 : N + 1 = 4 * r := by omega
        have hset :
            (Ioc ((N + 1) / 2) (N + 1)).filter Odd = (Ioc (N / 2) N).filter Odd := by
          ext x
          simp only [mem_filter, mem_Ioc]
          constructor <;> rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩ <;> exact ⟨⟨by omega, by omega⟩, ⟨t, rfl⟩⟩
        rw [hset, hN4, reflection_moebius_four r hr_pos]
        ring



/-- Flujo neto unificado por paridad (-1)^j en el primer cuadrante ξ ∈ [0, 1/4]. -/
def DeltaFlow (N : ℕ) (ξ : ℝ) : ℝ :=
  ∑ m ∈ (Ioc (N / 2) N).filter Odd,
    ∑ j ∈ (Icc 1 (Nat.floor (2 * (m : ℝ) * ξ))).filter (fun j => Nat.Coprime j m),
      (-1 : ℝ) ^ j

private lemma coprime_sub_self_left {k m : ℕ} (hkm : k ≤ m) :
    Nat.Coprime (m - k) m ↔ Nat.Coprime k m := by
  have h1 : ∀ a b : ℕ, a ≤ b → Nat.Coprime a b → Nat.Coprime (b - a) b := by
    intro a b hab hcop
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd : Nat.gcd (b - a) b ∣ Nat.gcd a b := by
      refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right _ _)
      have hsub : b - (b - a) = a := Nat.sub_sub_self hab
      have h := Nat.dvd_sub (Nat.gcd_dvd_right (b - a) b) (Nat.gcd_dvd_left (b - a) b)
      rwa [hsub] at h
    rw [hcop.gcd_eq_one] at hdvd
    exact Nat.dvd_one.mp hdvd
  exact ⟨fun h => by simpa [Nat.sub_sub_self hkm] using h1 (m - k) m (Nat.sub_le m k) h,
         h1 k m hkm⟩

private lemma R_eq_two_sum_half (m : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    R m = 2 * ∑ k ∈ (Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m),
      Real.cos (2 * π * (k : ℝ) / (m : ℝ)) := by
  unfold R Omega
  have hlt : (Icc 1 m).filter (fun k => Nat.Coprime k m) =
      (Icc 1 (m - 1)).filter (fun k => Nat.Coprime k m) := by
    ext k
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hcop⟩
      refine ⟨⟨h1, ?_⟩, hcop⟩
      by_contra h
      have hkm : k = m := by omega
      subst hkm
      rw [Nat.coprime_self] at hcop
      omega
    · rintro ⟨⟨h1, h2⟩, hcop⟩
      exact ⟨⟨h1, by omega⟩, hcop⟩
  rw [hlt]
  set K := (m - 1) / 2
  have hsplit :
      (Icc 1 (m - 1)).filter (fun k => Nat.Coprime k m) =
        (Icc 1 K).filter (fun k => Nat.Coprime k m) ∪
        (Icc (K + 1) (m - 1)).filter (fun k => Nat.Coprime k m) := by
    ext k; simp only [mem_union, mem_filter, mem_Icc]; omega
  have hdisj : Disjoint ((Icc 1 K).filter (fun k => Nat.Coprime k m))
      ((Icc (K + 1) (m - 1)).filter (fun k => Nat.Coprime k m)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [mem_filter, mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj]
  have hbij :
      ∑ k ∈ (Icc (K + 1) (m - 1)).filter (fun k => Nat.Coprime k m),
        Real.cos (2 * π * (k : ℝ) / (m : ℝ)) =
      ∑ k ∈ (Icc 1 K).filter (fun k => Nat.Coprime k m),
        Real.cos (2 * π * (k : ℝ) / (m : ℝ)) := by
    refine Finset.sum_bij (fun k _ => m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk ⊢
      rcases hm_odd with ⟨t, rfl⟩
      exact ⟨⟨by omega, by omega⟩, (coprime_sub_self_left (by omega)).mpr hk.2⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [mem_filter, mem_Icc] at hk₁ hk₂
      omega
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      rcases hm_odd with ⟨t, rfl⟩
      refine ⟨2 * t + 1 - k, ?_, by omega⟩
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, (coprime_sub_self_left (by omega)).mpr hk.2⟩
    · intro k hk
      simp only [mem_filter, mem_Icc] at hk
      have hkm : k ≤ m := by omega
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have harg : 2 * π * ((m - k : ℕ) : ℝ) / (m : ℝ) =
          2 * π - 2 * π * (k : ℝ) / (m : ℝ) := by
        rw [Nat.cast_sub hkm]; field_simp [hm0]
      rw [harg, Real.cos_two_pi_sub]
  rw [hbij]
  ring

private lemma sum_cos_bijection (m : ℕ) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∑ j ∈ (Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m),
      (-1 : ℝ) ^ j * Real.cos (π * (j : ℝ) / (m : ℝ)) =
    ∑ k ∈ (Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m),
      Real.cos (2 * π * (k : ℝ) / (m : ℝ)) := by
  set K := (m - 1) / 2
  have h2m : Nat.Coprime 2 m :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by rcases hm_odd with ⟨t, rfl⟩; omega)
  refine Finset.sum_bij (fun j _ => if Even j then j / 2 else (m - j) / 2) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    rcases hm_odd with ⟨t, rfl⟩
    by_cases hev : Even j
    · rw [ite_eq_left hev]
      rcases hev with ⟨r, rfl⟩
      have h2r : r + r = 2 * r := by ring
      have hr : (r + r) / 2 = r := by omega
      have hcop : Nat.Coprime r (2 * t + 1) := by
        have := hj.2; rw [h2r] at this; exact (Nat.coprime_mul_iff_left.mp this).2
      rw [hr]
      exact ⟨⟨by omega, by omega⟩, hcop⟩
    · rw [ite_eq_right hev]
      have hsub_cop : Nat.Coprime (2 * t + 1 - j) (2 * t + 1) :=
        (coprime_sub_self_left (by omega)).mpr hj.2
      have hsub_ev : 2 * ((2 * t + 1 - j) / 2) = 2 * t + 1 - j := by
        rcases Nat.not_even_iff_odd.mp hev with ⟨r, rfl⟩; omega
      have hcop : Nat.Coprime ((2 * t + 1 - j) / 2) (2 * t + 1) := by
        rw [← hsub_ev] at hsub_cop; exact (Nat.coprime_mul_iff_left.mp hsub_cop).2
      exact ⟨⟨by omega, by omega⟩, hcop⟩
  · intro j₁ hj₁ j₂ hj₂ heq
    simp only [mem_filter, mem_Icc] at hj₁ hj₂
    rcases hm_odd with ⟨t, rfl⟩
    by_cases h1 : Even j₁ <;> by_cases h2 : Even j₂ <;> simp only [h1, h2, ↓reduceIte] at heq
    · rcases h1 with ⟨r₁, rfl⟩; rcases h2 with ⟨r₂, rfl⟩; omega
    · rcases h1 with ⟨r₁, rfl⟩; rcases Nat.not_even_iff_odd.mp h2 with ⟨r₂, rfl⟩; omega
    · rcases Nat.not_even_iff_odd.mp h1 with ⟨r₁, rfl⟩; rcases h2 with ⟨r₂, rfl⟩; omega
    · rcases Nat.not_even_iff_odd.mp h1 with ⟨r₁, rfl⟩
      rcases Nat.not_even_iff_odd.mp h2 with ⟨r₂, rfl⟩; omega
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk
    rcases hm_odd with ⟨t, rfl⟩
    have hcop2k : Nat.Coprime (2 * k) (2 * t + 1) := h2m.mul_left hk.2
    by_cases hle : 2 * k ≤ K
    · refine ⟨2 * k, ?_, ?_⟩
      · simp only [mem_filter, mem_Icc]; exact ⟨⟨by omega, hle⟩, hcop2k⟩
      · simp only [even_two, Even.mul_right, ↓reduceIte]; omega
    · refine ⟨2 * t + 1 - 2 * k, ?_, ?_⟩
      · simp only [mem_filter, mem_Icc]
        exact ⟨⟨by omega, by omega⟩, (coprime_sub_self_left (by omega)).mpr hcop2k⟩
      · have hnot : ¬ Even (2 * t + 1 - 2 * k) := by
          rw [Nat.not_even_iff_odd]; refine ⟨t - k, by omega⟩
        simp only [hnot, ↓reduceIte]; omega
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hev : Even j
    · rw [ite_eq_left hev, hev.neg_one_pow, one_mul]
      rcases hev with ⟨r, rfl⟩
      have hr : (r + r) / 2 = r := by omega
      rw [hr]; congr 1; push_cast; ring
    · rw [ite_eq_right hev]
      have hodd : Odd j := Nat.not_even_iff_odd.mp hev
      rw [hodd.neg_one_pow]
      have hdiv : 2 * (((m - j) / 2 : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := by
        rcases hm_odd with ⟨t, rfl⟩
        rcases hodd with ⟨r, rfl⟩
        have hnat : 2 * ((2 * t + 1 - (2 * r + 1)) / 2) = 2 * t + 1 - (2 * r + 1) := by omega
        have hcast : ((2 * ((2 * t + 1 - (2 * r + 1)) / 2) : ℕ) : ℝ) =
            ((2 * t + 1 - (2 * r + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub (by omega)] at hcast
        simpa [Nat.cast_mul] using hcast
      have harg : 2 * π * (((m - j) / 2 : ℕ) : ℝ) / (m : ℝ) =
          π - π * (j : ℝ) / (m : ℝ) := by
        calc
          2 * π * (((m - j) / 2 : ℕ) : ℝ) / (m : ℝ)
              = π * (2 * (((m - j) / 2 : ℕ) : ℝ)) / (m : ℝ) := by ring
          _ = π * ((m : ℝ) - (j : ℝ)) / (m : ℝ) := by rw [hdiv]
          _ = π - π * (j : ℝ) / (m : ℝ) := by field_simp [hm0]
      rw [harg, Real.cos_pi_sub]
      ring

private lemma integral_sin_indicator (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) :
    IntervalIntegrable (fun ξ => if a ≤ ξ then Real.sin (2 * π * ξ) else 0) volume 0 (1 / 4) ∧
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (if a ≤ ξ then Real.sin (2 * π * ξ) else 0) =
      Real.cos (2 * π * a) / (2 * π) := by
  let g : ℝ → ℝ := fun ξ => if a ≤ ξ then Real.sin (2 * π * ξ) else 0
  have h1_ae : g =ᵐ[volume.restrict (Set.uIoc 0 a)] (fun _ => (0 : ℝ)) := by
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ a} = 0)] with x hx hmem
    rw [Set.uIoc_of_le ha0] at hmem
    have hlt : x < a := lt_of_le_of_ne hmem.2 hx
    simp [g, not_le.mpr hlt]
  have h2_ae : g =ᵐ[volume.restrict (Set.uIoc a (1 / 4))] (fun ξ => Real.sin (2 * π * ξ)) := by
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hmem => ?_
    rw [Set.uIoc_of_le ha1] at hmem
    simp [g, le_of_lt hmem.1]
  have hint1 : IntervalIntegrable g volume 0 a :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae h1_ae.symm
  have hint2 : IntervalIntegrable g volume a (1 / 4) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a (1 / 4)).congr_ae h2_ae.symm
  refine ⟨hint1.trans hint2, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hv1 : ∫ ξ in (0 : ℝ)..a, g ξ = 0 := by
    rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_restrict_iff' measurableSet_uIoc |>.mp h1_ae),
        intervalIntegral.integral_zero]
  have hv2 : ∫ ξ in a..(1 / 4 : ℝ), g ξ = Real.cos (2 * π * a) / (2 * π) := by
    rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_restrict_iff' measurableSet_uIoc |>.mp h2_ae)]
    have hderiv : ∀ ξ ∈ Set.uIcc a (1 / 4),
        HasDerivAt (fun t => -Real.cos (2 * π * t) / (2 * π)) (Real.sin (2 * π * ξ)) ξ := by
      intro ξ _
      have hlin : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (2 * π)
      have hcos := (Real.hasDerivAt_cos (2 * π * ξ)).comp ξ hlin
      have hneg := hcos.neg.div_const (2 * π)
      have hsimp : -(-Real.sin (2 * π * ξ) * (2 * π)) / (2 * π) = Real.sin (2 * π * ξ) := by
        have hpi : (2 * π : ℝ) ≠ 0 := by positivity
        field_simp [hpi]
      simpa [hsimp] using hneg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable a (1 / 4))]
    have hpi2 : 2 * π * (1 / 4 : ℝ) = π / 2 := by ring
    rw [hpi2, Real.cos_pi_div_two]
    ring
  rw [hv1, hv2, zero_add]

/-- Teorema de Absorción de Frontera en ξ = 1/4: cos(π/2) = 0 elimina los residuos de borde. -/
theorem quadrant_integral_exact (N : ℕ) (hN : 2 ≤ N) :
    (B N : ℝ) = 4 * π * ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * ξ) * DeltaFlow N ξ := by
  let S : Finset ℕ := (Ioc (N / 2) N).filter Odd
  let term (m j : ℕ) (ξ : ℝ) : ℝ :=
    (-1 : ℝ) ^ j * (if (j : ℝ) / (2 * (m : ℝ)) ≤ ξ then Real.sin (2 * π * ξ) else 0)
  have hcongr : ∀ ξ ∈ Set.uIoc (0 : ℝ) (1 / 4 : ℝ),
      Real.sin (2 * π * ξ) * DeltaFlow N ξ =
      ∑ m ∈ S, ∑ j ∈ (Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m), term m j ξ := by
    intro ξ hξ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hξ
    unfold DeltaFlow
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [S, mem_filter, mem_Ioc] at hm
    have hm3 : 3 ≤ m := by rcases hm.2 with ⟨t, rfl⟩; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [Finset.mul_sum]
    have hξ0 : 0 ≤ ξ := le_of_lt hξ.1
    have hfl_le : Nat.floor (2 * (m : ℝ) * ξ) ≤ (m - 1) / 2 := by
      rcases hm.2 with ⟨t, rfl⟩
      have hlt : 2 * ((2 * t + 1 : ℕ) : ℝ) * ξ < ((t + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [hξ.2, Nat.cast_nonneg (α := ℝ) t]
      have hfl : Nat.floor (2 * ((2 * t + 1 : ℕ) : ℝ) * ξ) < t + 1 :=
        (Nat.floor_lt (by positivity)).mpr hlt
      omega
    have hfilt :
        (Icc 1 (Nat.floor (2 * (m : ℝ) * ξ))).filter (fun j => Nat.Coprime j m) =
        ((Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m)).filter
          (fun (j : ℕ) => (j : ℝ) / (2 * (m : ℝ)) ≤ ξ) := by
      ext j
      simp only [mem_filter, mem_Icc]
      have hiff : j ≤ Nat.floor (2 * (m : ℝ) * ξ) ↔ (j : ℝ) / (2 * (m : ℝ)) ≤ ξ := by
        rw [Nat.le_floor_iff (by positivity), div_le_iff₀ (by positivity), mul_comm ξ]
      rw [hiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, hcop⟩
        have hjK : j ≤ (m - 1) / 2 := le_trans (hiff.mpr h2) hfl_le
        exact ⟨⟨⟨h1, hjK⟩, hcop⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, hcop⟩, h2⟩
        exact ⟨⟨h1, h2⟩, hcop⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [term]
    split_ifs <;> ring
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hcongr)]
  have hint_m : ∀ m ∈ S,
      IntervalIntegrable
        (fun ξ => ∑ j ∈ (Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m), term m j ξ)
        volume 0 (1 / 4) := by
    intro m hm
    refine intervalIntegrable_finset_sum' _ _ fun j hj => ?_
    simp only [S, mem_filter, mem_Ioc] at hm
    simp only [mem_filter, mem_Icc] at hj
    have hm3 : 3 ≤ m := by rcases hm.2 with ⟨t, rfl⟩; omega
    have ha0 : 0 ≤ (j : ℝ) / (2 * (m : ℝ)) := by positivity
    have ha1 : (j : ℝ) / (2 * (m : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4j : j * 4 ≤ 1 * (2 * m) := by omega
      exact_mod_cast h4j
    exact (integral_sin_indicator _ ha0 ha1).1.const_mul ((-1 : ℝ) ^ j)
  rw [integral_finset_sum' S _ hint_m, Finset.mul_sum]
  have hB : (B N : ℝ) = ∑ m ∈ S, (μ m : ℝ) := by
    exact_mod_cast mertens_reduction_odd_octave N
  rw [hB]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [S, mem_filter, mem_Ioc] at hm
  have hm3 : 3 ≤ m := by rcases hm.2 with ⟨t, rfl⟩; omega
  have hint_j : ∀ j ∈ (Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m),
      IntervalIntegrable (term m j) volume 0 (1 / 4) := by
    intro j hj
    simp only [mem_filter, mem_Icc] at hj
    have ha0 : 0 ≤ (j : ℝ) / (2 * (m : ℝ)) := by positivity
    have ha1 : (j : ℝ) / (2 * (m : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h4j : j * 4 ≤ 1 * (2 * m) := by omega
      exact_mod_cast h4j
    exact (integral_sin_indicator _ ha0 ha1).1.const_mul ((-1 : ℝ) ^ j)
  rw [integral_finset_sum' _ _ hint_j, Finset.mul_sum]
  rw [← ramanujan_projection_eq_moebius m (by omega), R_eq_two_sum_half m hm.2 hm3,
      ← sum_cos_bijection m hm.2 hm3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [mem_filter, mem_Icc] at hj
  have ha0 : 0 ≤ (j : ℝ) / (2 * (m : ℝ)) := by positivity
  have ha1 : (j : ℝ) / (2 * (m : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4j : j * 4 ≤ 1 * (2 * m) := by omega
    exact_mod_cast h4j
  dsimp only [term]
  rw [intervalIntegral.integral_const_mul, (integral_sin_indicator _ ha0 ha1).2]
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * π * ((j : ℝ) / (2 * (m : ℝ))) = π * (j : ℝ) / (m : ℝ) := by
    field_simp [hm0]
  rw [harg]
  field_simp [hpi]
  ring

/-- Onda cuadrada centrada de Rademacher s(t) = (1/2) * (-1)^⌊t⌋. -/
def sRad (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((-1 : ℝ) ^ (Int.floor t))

/-- Zona Rápida (c ∈ (N/2, N] impar) donde B(N/c) = B(1) = 1. -/
def ZFast (N : ℕ) (ξ : ℝ) : ℝ :=
  ∑ c ∈ (Ioc (N / 2) N).filter Odd, sRad (2 * (c : ℝ) * ξ)

/-- Zona de Ecos de Sub-Fronteras Pasadas (3 ≤ c ≤ N/3 impar). -/
def ZEcho (N : ℕ) (ξ : ℝ) : ℝ :=
  ∑ c ∈ (Icc 3 (N / 3)).filter Odd, sRad (2 * (c : ℝ) * ξ) * (B (N / c) : ℝ)

/-- Identidad clásica de Mertens: ∑_{k=1}^x B(x/k) = 1 para todo x ≥ 1. -/
theorem mertens_sum_div_eq_one (x : ℕ) (hx : 1 ≤ x) :
    ∑ k ∈ Icc 1 x, B (x / k) = 1 := by
  unfold B
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => (μ p.2 : ℤ))]
  have hbij :
      ∑ p ∈ (Icc 1 x).sigma (fun k => Icc 1 (x / k)), (μ p.2 : ℤ) =
      ∑ q ∈ (Icc 1 x).sigma (fun n => n.divisors), (μ q.2 : ℤ) := by
    refine Finset.sum_bij (fun p _ => ⟨p.1 * p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hk1, _⟩, ⟨hd1, hdk⟩⟩
      have hmul_le : p.2 * p.1 ≤ x := (Nat.le_div_iff_mul_le (by omega)).mp hdk
      have hpos : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      refine ⟨⟨hpos, by rw [mul_comm]; exact hmul_le⟩, ⟨dvd_mul_left p.2 p.1, by omega⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨k₁, d₁⟩
      rcases p₂ with ⟨k₂, d₂⟩
      simp only [mem_sigma, mem_Icc] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hmul, rfl⟩
      have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right (by omega) hmul
      rw [hk]
    · intro q hq
      rcases q with ⟨n, d⟩
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hq
      rcases hq with ⟨⟨hn1, hnx⟩, ⟨hdvd, hn0⟩⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hkmul : (n / d) * d = n := Nat.div_mul_cancel hdvd
      have hk_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have hk_le : n / d ≤ x := le_trans (Nat.div_le_self n d) hnx
      have hd_le : d ≤ x / (n / d) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm, hkmul]; exact hnx)
      refine ⟨⟨n / d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_Icc]
        exact ⟨⟨hk_pos, hk_le⟩, ⟨hd_pos, hd_le⟩⟩
      · simp only [hkmul]
    · intro _ _
      rfl
  rw [hbij, Finset.sum_sigma]
  have hdiv : ∀ n ∈ Icc 1 x, ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
    intro n hn
    simp only [mem_Icc] at hn
    exact sum_divisors_moebius_int n hn.1
  rw [Finset.sum_congr rfl hdiv]
  simp [hx]

/-- Ley de Conservación Impar: ∑_{1 ≤ c ≤ N, c impar} B(N/c) = 0 para todo N ≥ 2. -/
theorem odd_subfrontier_cancellation (N : ℕ) (hN : 2 ≤ N) :
    ∑ c ∈ (Icc 1 N).filter Odd, B (N / c) = 0 := by
  have h1 : ∑ k ∈ Icc 1 N, B (N / k) = 1 := mertens_sum_div_eq_one N (by omega)
  have h2 : ∑ k ∈ Icc 1 (N / 2), B ((N / 2) / k) = 1 :=
    mertens_sum_div_eq_one (N / 2) (by omega)
  have hsplit :
      ∑ k ∈ (Icc 1 N).filter Odd, B (N / k) +
      ∑ k ∈ (Icc 1 N).filter (fun k => ¬ Odd k), B (N / k) = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, h1]
  have heven :
      ∑ k ∈ (Icc 1 N).filter (fun k => ¬ Odd k), B (N / k) =
      ∑ k' ∈ Icc 1 (N / 2), B ((N / 2) / k') := by
    refine Finset.sum_bij (fun k _ => k / 2) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [mem_filter, mem_Icc, Nat.not_odd_iff_even] at hk
      simp only [mem_Icc]
      rcases hk.2 with ⟨r, rfl⟩
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [mem_filter, mem_Icc, Nat.not_odd_iff_even] at hk₁ hk₂
      rcases hk₁.2 with ⟨r₁, rfl⟩
      rcases hk₂.2 with ⟨r₂, rfl⟩
      omega
    · intro k' hk'
      simp only [mem_Icc] at hk'
      refine ⟨2 * k', ?_, by omega⟩
      simp only [mem_filter, mem_Icc, Nat.not_odd_iff_even]
      exact ⟨⟨by omega, by omega⟩, ⟨k', by ring⟩⟩
    · intro k hk
      simp only [mem_filter, mem_Icc, Nat.not_odd_iff_even] at hk
      rcases hk.2 with ⟨r, rfl⟩
      have : (r + r) / 2 = r := by omega
      rw [this, Nat.div_div_eq_div_mul]
      congr 2
      ring
  rw [heven, h2] at hsplit
  omega

private lemma sum_negOnePow_Icc_floor (t : ℝ) (ht : 0 ≤ t) :
    ∑ r ∈ Icc 1 (Nat.floor t), (-1 : ℝ) ^ r = sRad t - (1 / 2 : ℝ) := by
  have hnat : ∀ K : ℕ, ∑ r ∈ Icc 1 K, (-1 : ℝ) ^ r = (1 / 2 : ℝ) * (-1 : ℝ) ^ K - (1 / 2 : ℝ) := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
      ring
  rw [hnat (Nat.floor t)]
  unfold sRad
  have hfl : Int.floor t = (Nat.floor t : ℤ) :=
    Int.floor_eq_iff.mpr (by simpa using ⟨Nat.floor_le ht, Nat.lt_floor_add_one t⟩)
  rw [hfl, zpow_natCast]

private lemma natFloor_mul_div (d : ℕ) (hd : 0 < d) (x : ℝ) (hx : 0 ≤ x) :
    Nat.floor ((d : ℝ) * x) / d = Nat.floor x := by
  apply le_antisymm
  · refine Nat.le_floor ?_
    have h1 : ((Nat.floor ((d : ℝ) * x) / d : ℕ) : ℝ) * (d : ℝ) ≤ (d : ℝ) * x := by
      calc
        ((Nat.floor ((d : ℝ) * x) / d : ℕ) : ℝ) * (d : ℝ)
            = (((Nat.floor ((d : ℝ) * x) / d) * d : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (Nat.floor ((d : ℝ) * x) : ℝ) := by exact_mod_cast Nat.div_mul_le_self _ d
        _ ≤ (d : ℝ) * x := Nat.floor_le (by positivity)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    nlinarith
  · rw [Nat.le_div_iff_mul_le hd]
    refine Nat.le_floor ?_
    have hle : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    calc
      ((Nat.floor x * d : ℕ) : ℝ) = (Nat.floor x : ℝ) * (d : ℝ) := by push_cast; rfl
      _ ≤ x * (d : ℝ) := mul_le_mul_of_nonneg_right hle hd_nonneg
      _ = (d : ℝ) * x := mul_comm _ _

/-- Descomposición Puntual Exacta en Ondas de Rademacher sobre [0, 1/4). -/
theorem rademacher_pointwise_decomp (N : ℕ) (hN : 2 ≤ N) (ξ : ℝ)
    (hξ0 : 0 ≤ ξ) (hξ1 : ξ < 1 / 4) :
    DeltaFlow N ξ = (1 / 2 : ℝ) * (B N : ℝ) + ZFast N ξ + ZEcho N ξ := by
  have hinner : ∀ m ∈ (Ioc (N / 2) N).filter Odd,
      ∑ j ∈ (Icc 1 (Nat.floor (2 * (m : ℝ) * ξ))).filter (fun j => Nat.Coprime j m),
        (-1 : ℝ) ^ j =
      ∑ d ∈ m.divisors, (μ d : ℝ) * (sRad (2 * ((m / d : ℕ) : ℝ) * ξ) - (1 / 2 : ℝ)) := by
    intro m hm
    simp only [mem_filter, mem_Ioc] at hm
    rcases hm with ⟨⟨hm_lo, hm_hi⟩, hm_odd⟩
    have hm_pos : 1 ≤ m := by omega
    have hdet :
        ∑ j ∈ (Icc 1 (Nat.floor (2 * (m : ℝ) * ξ))).filter (fun j => Nat.Coprime j m),
          (-1 : ℝ) ^ j =
        ∑ j ∈ Icc 1 (Nat.floor (2 * (m : ℝ) * ξ)),
          (-1 : ℝ) ^ j * ∑ d ∈ (Nat.gcd j m).divisors, (μ d : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hg_pos : 1 ≤ Nat.gcd j m := Nat.gcd_pos_of_pos_right j (by omega)
      have hμg : ∑ d ∈ (Nat.gcd j m).divisors, (μ d : ℝ) = if Nat.gcd j m = 1 then 1 else 0 := by
        exact_mod_cast sum_divisors_moebius_int (Nat.gcd j m) hg_pos
      rw [hμg]
      unfold Nat.Coprime
      split_ifs <;> ring
    rw [hdet]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => (-1 : ℝ) ^ p.1 * (μ p.2 : ℝ))]
    have hswap :
        ∑ p ∈ (Icc 1 (Nat.floor (2 * (m : ℝ) * ξ))).sigma (fun j => (Nat.gcd j m).divisors),
          (-1 : ℝ) ^ p.1 * (μ p.2 : ℝ) =
        ∑ q ∈ m.divisors.sigma (fun d => Icc 1 (Nat.floor (2 * (m : ℝ) * ξ) / d)),
          (μ q.1 : ℝ) * (-1 : ℝ) ^ (q.1 * q.2) := by
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨hj1, hj2⟩, ⟨hd_gcd, _⟩⟩
        have hd_j : p.2 ∣ p.1 := dvd_trans hd_gcd (Nat.gcd_dvd_left p.1 m)
        have hd_m : p.2 ∣ m := dvd_trans hd_gcd (Nat.gcd_dvd_right p.1 m)
        have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hd_m (by omega)
        exact ⟨⟨hd_m, by omega⟩, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd_j) hd_pos,
          Nat.div_le_div_right hj2⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
        rcases p₁ with ⟨j₁, d₁⟩
        rcases p₂ with ⟨j₂, d₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨rfl, hdiv⟩
        have hd₁ : d₁ ∣ j₁ := dvd_trans hp₁.2.1 (Nat.gcd_dvd_left j₁ m)
        have hd₂ : d₁ ∣ j₂ := dvd_trans hp₂.2.1 (Nat.gcd_dvd_left j₂ m)
        have hj : j₁ = j₂ := by
          rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hdiv]
        subst hj; rfl
      · intro q hq
        rcases q with ⟨d, r⟩
        simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hq
        rcases hq with ⟨⟨hd_m, _⟩, ⟨hr1, hr2⟩⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_m (by omega)
        refine ⟨⟨d * r, d⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
          have hmul_le : d * r ≤ Nat.floor (2 * (m : ℝ) * ξ) := by
            rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hr2
          exact ⟨⟨Nat.mul_pos hd_pos (by omega), hmul_le⟩,
            ⟨Nat.dvd_gcd (dvd_mul_right d r) hd_m,
             ne_of_gt (Nat.gcd_pos_of_pos_right _ (by omega))⟩⟩
        · simp [Nat.mul_div_cancel_left r hd_pos]
      · intro p hp
        simp only [mem_sigma, Nat.mem_divisors] at hp
        have hd_j : p.2 ∣ p.1 := dvd_trans hp.2.1 (Nat.gcd_dvd_left p.1 m)
        rw [Nat.mul_div_cancel' hd_j, mul_comm]
    rw [hswap, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Nat.mem_divisors] at hd
    dsimp only
    rw [← Finset.mul_sum]
    congr 1
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
    have hd_odd : Odd d := hm_odd.of_dvd_nat hd.1
    have hpow_odd : ∀ r ∈ Icc 1 (Nat.floor (2 * (m : ℝ) * ξ) / d),
        (-1 : ℝ) ^ (d * r) = (-1 : ℝ) ^ r := by
      intro r _
      rw [pow_mul, hd_odd.neg_one_pow]
    rw [Finset.sum_congr rfl hpow_odd]
    have hfl_eq :
        Nat.floor (2 * (m : ℝ) * ξ) / d = Nat.floor (2 * ((m / d : ℕ) : ℝ) * ξ) := by
      have hm_eq : (m : ℝ) = (d : ℝ) * ((m / d : ℕ) : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd.1).symm
      have harg : 2 * (m : ℝ) * ξ = (d : ℝ) * (2 * ((m / d : ℕ) : ℝ) * ξ) := by
        rw [hm_eq]; ring
      rw [harg]
      exact natFloor_mul_div d hd_pos (2 * ((m / d : ℕ) : ℝ) * ξ) (by positivity)
    rw [hfl_eq]
    exact sum_negOnePow_Icc_floor (2 * ((m / d : ℕ) : ℝ) * ξ) (by positivity)
  unfold DeltaFlow
  rw [Finset.sum_congr rfl hinner,
      ← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => (μ p.2 : ℝ) * (sRad (2 * ((p.1 / p.2 : ℕ) : ℝ) * ξ) - (1 / 2 : ℝ)))]
  have hreidx :
      ∑ p ∈ ((Ioc (N / 2) N).filter Odd).sigma (fun m => m.divisors),
        (μ p.2 : ℝ) * (sRad (2 * ((p.1 / p.2 : ℕ) : ℝ) * ξ) - (1 / 2 : ℝ)) =
      ∑ q ∈ ((Icc 1 N).filter Odd).sigma (fun c => (Ioc ((N / c) / 2) (N / c)).filter Odd),
        (sRad (2 * (q.1 : ℝ) * ξ) - (1 / 2 : ℝ)) * (μ q.2 : ℝ) := by
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_filter, mem_Ioc, mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨⟨hm1, hm2⟩, hm_odd⟩, ⟨hd_m, _⟩⟩
      have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hd_m (by omega)
      have hc_pos : 0 < p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hd_m) hd_pos
      have hc_odd : Odd (p.1 / p.2) := hm_odd.of_dvd_nat (Nat.div_dvd_of_dvd hd_m)
      have hd_odd : Odd p.2 := hm_odd.of_dvd_nat hd_m
      have hprod : (p.1 / p.2) * p.2 = p.1 := Nat.div_mul_cancel hd_m
      have hd_le : p.2 ≤ N / (p.1 / p.2) :=
        (Nat.le_div_iff_mul_le hc_pos).mpr (by rw [mul_comm, hprod]; exact hm2)
      have hd_gt : (N / (p.1 / p.2)) / 2 < p.2 := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul,
            Nat.div_lt_iff_lt_mul hc_pos, mul_comm, hprod]
        exact hm1
      exact ⟨⟨⟨hc_pos, le_trans (Nat.div_le_self p.1 p.2) hm2⟩, hc_odd⟩, ⟨⟨hd_gt, hd_le⟩, hd_odd⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨m₁, d₁⟩
      rcases p₂ with ⟨m₂, d₂⟩
      simp only [mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hc, rfl⟩
      have hm : m₁ = m₂ := by
        rw [← Nat.div_mul_cancel hp₁.2.1, ← Nat.div_mul_cancel hp₂.2.1, hc]
      subst hm; rfl
    · intro q hq
      rcases q with ⟨c, d⟩
      simp only [mem_sigma, mem_filter, mem_Icc, mem_Ioc] at hq
      rcases hq with ⟨⟨⟨hc1, hc2⟩, hc_odd⟩, ⟨⟨hd1, hd2⟩, hd_odd⟩⟩
      have hc_pos : 0 < c := by omega
      have hcd_le : c * d ≤ N := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc_pos).mp hd2
      have hcd_gt : N / 2 < c * d := by
        rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul,
            Nat.div_lt_iff_lt_mul hc_pos, mul_comm] at hd1
        exact hd1
      refine ⟨⟨c * d, d⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_filter, mem_Ioc, Nat.mem_divisors]
        exact ⟨⟨⟨hcd_gt, hcd_le⟩, hc_odd.mul hd_odd⟩, ⟨dvd_mul_left d c, by omega⟩⟩
      · simp [Nat.mul_div_cancel c (show 0 < d by omega)]
    · intro _ _
      ring
  rw [hreidx, Finset.sum_sigma]
  have hcollapse :
      ∑ c ∈ (Icc 1 N).filter Odd,
        ∑ d ∈ (Ioc ((N / c) / 2) (N / c)).filter Odd,
          (sRad (2 * (c : ℝ) * ξ) - (1 / 2 : ℝ)) * (μ d : ℝ) =
      ∑ c ∈ (Icc 1 N).filter Odd,
        (sRad (2 * (c : ℝ) * ξ) - (1 / 2 : ℝ)) * (B (N / c) : ℝ) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    exact_mod_cast (mertens_reduction_odd_octave (N / c)).symm
  rw [hcollapse]
  have hsub_split :
      ∑ c ∈ (Icc 1 N).filter Odd, (sRad (2 * (c : ℝ) * ξ) - (1 / 2 : ℝ)) * (B (N / c) : ℝ) =
      ∑ c ∈ (Icc 1 N).filter Odd, sRad (2 * (c : ℝ) * ξ) * (B (N / c) : ℝ) -
      (1 / 2 : ℝ) * ∑ c ∈ (Icc 1 N).filter Odd, (B (N / c) : ℝ) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsub_split]
  have hzero : ∑ c ∈ (Icc 1 N).filter Odd, (B (N / c) : ℝ) = 0 := by
    exact_mod_cast odd_subfrontier_cancellation N hN
  rw [hzero, mul_zero, sub_zero]
  have h1mem : 1 ∈ (Icc 1 N).filter Odd := by
    simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, by omega⟩, odd_one⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have hs1 : sRad (2 * ((1 : ℕ) : ℝ) * ξ) * (B (N / 1) : ℝ) = (1 / 2 : ℝ) * (B N : ℝ) := by
    unfold sRad
    have hfl0 : Int.floor (2 * ((1 : ℕ) : ℝ) * ξ) = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hfl0, zpow_zero, mul_one, Nat.div_one]
  rw [hs1]
  have herase : ((Icc 1 N).filter Odd).erase 1 = (Icc 3 N).filter Odd := by
    ext c
    simp only [mem_erase, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hc1, ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩⟩
      exact ⟨⟨by omega, h2⟩, ⟨k, rfl⟩⟩
    · rintro ⟨⟨h1, h2⟩, hc_odd⟩
      exact ⟨by omega, ⟨⟨by omega, h2⟩, hc_odd⟩⟩
  rw [herase]
  rw [← Finset.sum_filter_add_sum_filter_not ((Icc 3 N).filter Odd) (fun c => c ≤ N / 3)]
  have hEchoSet :
      ((Icc 3 N).filter Odd).filter (fun c => c ≤ N / 3) = (Icc 3 (N / 3)).filter Odd := by
    ext c; simp only [mem_filter, mem_Icc]
    exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, by omega⟩, h.2⟩, h.1.2⟩⟩
  rw [hEchoSet]
  set rem := ((Icc 3 N).filter Odd).filter (fun c => ¬ c ≤ N / 3)
  rw [← Finset.sum_filter_add_sum_filter_not rem (fun c => c ≤ N / 2)]
  have hMidZero :
      ∑ c ∈ rem.filter (fun c => c ≤ N / 2), sRad (2 * (c : ℝ) * ξ) * (B (N / c) : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun c hc => ?_
    simp only [rem, mem_filter, mem_Icc] at hc
    have hNc2 : N / c = 2 := by
      apply le_antisymm
      · have : N < 3 * c := by omega
        exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hB2 : B 2 = 0 := B_two
    rw [hNc2, hB2, Int.cast_zero, mul_zero]
  rw [hMidZero, zero_add]
  have hFastSet :
      rem.filter (fun c => ¬ c ≤ N / 2) = (Ioc (N / 2) N).filter Odd := by
    ext c
    simp only [rem, mem_filter, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨⟨_, h2⟩, hodd⟩, _⟩, hgt⟩
      exact ⟨⟨by omega, h2⟩, hodd⟩
    · rintro ⟨⟨h1, h2⟩, ⟨k, rfl⟩⟩
      exact ⟨⟨⟨⟨by omega, h2⟩, ⟨k, rfl⟩⟩, by omega⟩, by omega⟩
  rw [hFastSet]
  have hFastEq :
      ∑ c ∈ (Ioc (N / 2) N).filter Odd, sRad (2 * (c : ℝ) * ξ) * (B (N / c) : ℝ) = ZFast N ξ := by
    unfold ZFast
    refine Finset.sum_congr rfl fun c hc => ?_
    simp only [mem_filter, mem_Ioc] at hc
    have hNc1 : N / c = 1 := by
      apply le_antisymm
      · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hB1 : B 1 = 1 := B_one
    rw [hNc1, hB1, Int.cast_one, mul_one]
  rw [hFastEq]
  unfold ZEcho
  ring



/-- Totiente de segundo orden de Jordan: J₂(d) = ∑_{k | d} μ(d/k) k². -/
def jordanJ2 (d : ℕ) : ℤ :=
  ∑ k ∈ d.divisors, (μ (d / k) : ℤ) * (k : ℤ) ^ 2

/-- Constante de contracción hiperbólica γ_{1/2} = ∑_{a ≥ 3, impar} a^{-3/2} ≈ 0.68876. -/
def gammaHalf : ℝ :=
  ∑' k : ℕ, ((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))

/-- Teorema de Contracción Estricta: γ_{1/2} < 1 mediante mayoración telescópica. -/
theorem contraction_gamma_lt_one : gammaHalf < 1 := by
  let f : ℕ → ℝ := fun k => ((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  let u : ℕ → ℝ := fun k => 1 / Real.sqrt (2 * (k : ℝ) + 1)
  let g : ℕ → ℝ := fun k => u k - u (k + 1)
  have hfg : ∀ k : ℕ, f k < g k := by
    intro k
    set a : ℝ := Real.sqrt (2 * (k : ℝ) + 1)
    set b : ℝ := Real.sqrt (2 * (k : ℝ) + 3)
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have ha_sq : a ^ 2 = 2 * (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hb_sq : b ^ 2 = 2 * (k : ℝ) + 3 := Real.sq_sqrt (by positivity)
    have hab : a < b := by
      apply Real.sqrt_lt_sqrt (by positivity)
      linarith
    have hf_eq : f k = 1 / (b ^ 2 * b) := by
      dsimp only [f]
      have hx : ((2 * k + 3 : ℕ) : ℝ) = b ^ 2 := by
        rw [hb_sq]; push_cast; ring
      have hpos : 0 < b ^ 2 := by positivity
      rw [hx, Real.rpow_neg (le_of_lt hpos)]
      have h32 : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
      rw [h32, Real.rpow_add hpos, Real.rpow_one, ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (le_of_lt hb_pos), one_div]
    have hg_eq : g k = 1 / a - 1 / b := by
      dsimp only [g, u]
      have hsucc : 2 * ((k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 3 := by
        push_cast; ring
      rw [hsucc]
    rw [hf_eq, hg_eq]
    have hdiff : b ^ 2 - a ^ 2 = 2 := by linarith
    have hkey : a * (b + a) < 2 * b ^ 2 := by nlinarith
    have hkey2 : a < (b - a) * b ^ 2 := by
      by_contra h
      push Not at h
      nlinarith
    have hden : 0 < b ^ 2 * b := by positivity
    rw [div_sub_div _ _ (ne_of_gt ha_pos) (ne_of_gt hb_pos), one_mul, mul_one,
        div_lt_div_iff₀ hden (mul_pos ha_pos hb_pos)]
    nlinarith
  have hu0 : u 0 = 1 := by
    dsimp only [u]; norm_num
  have hu_tendsto : Filter.Tendsto u Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨⌈1 / ε ^ 2⌉₊, fun n hn => ?_⟩
    have hu_pos : 0 < u n := div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    dsimp only [u]
    have h1 : 1 / ε ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
    have h2 : 1 / ε ^ 2 < 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h3 : (1 / ε) ^ 2 < (Real.sqrt (2 * (n : ℝ) + 1)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, one_pow]
      exact h2
    have h4 : 1 / ε < Real.sqrt (2 * (n : ℝ) + 1) := by
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) + 1), div_pos one_pos hε]
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    rwa [div_lt_iff₀ hε, mul_comm] at h4
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := fun k =>
    le_trans (Real.rpow_nonneg (by positivity) _) (le_of_lt (hfg k))
  have hg_hasSum : HasSum g 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hg_nonneg]
    have htel : (fun n => ∑ k ∈ range n, g k) = fun n => 1 - u n := by
      ext n
      simpa [g, hu0] using Finset.sum_range_sub' u n
    rw [htel]
    simpa using tendsto_const_nhds.sub hu_tendsto
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k => Real.rpow_nonneg (by positivity) _
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le hf_nonneg (fun k => le_of_lt (hfg k)) hg_hasSum.summable
  have hlt : ∑' k, f k < ∑' k, g k :=
    Summable.tsum_lt_tsum (i := 0) (fun k => le_of_lt (hfg k)) (hfg 0) hf_sum hg_hasSum.summable
  simpa [gammaHalf, f, hg_hasSum.tsum_eq] using hlt

private lemma sum_range_mul_eq (A B : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ range (A * B), f k = ∑ i ∈ range A, ∑ j ∈ range B, f (i * B + j) := by
  induction A with
  | zero => simp
  | succ A ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private lemma sum_negOnePow_range_odd (a : ℕ) (ha : Odd a) :
    ∑ r ∈ range a, (-1 : ℝ) ^ r = 1 := by
  rcases ha with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    rw [hodd.neg_one_pow, hev.neg_one_pow]
    ring

private lemma negOnePow_nat_eq_of_same_parity {u v : ℕ} (h : Even (u + v)) :
    (-1 : ℝ) ^ u = (-1 : ℝ) ^ v := by
  rcases Nat.even_or_odd u with hu | hu <;> rcases Nat.even_or_odd v with hv | hv
  · rw [hu.neg_one_pow, hv.neg_one_pow]
  · rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩; rcases h with ⟨c, hc⟩; omega
  · rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩; rcases h with ⟨c, hc⟩; omega
  · rw [hu.neg_one_pow, hv.neg_one_pow]

private lemma sum_negOnePow_div_eq_gcd_sq (c₁ c₂ : ℕ) (h₁ : Odd c₁) (h₂ : Odd c₂) :
    ∑ k ∈ range (c₁ * c₂), (-1 : ℝ) ^ (k / c₂ + k / c₁) =
      ((Nat.gcd c₁ c₂ : ℕ) : ℝ) ^ 2 := by
  have hpar : ∀ k : ℕ, (-1 : ℝ) ^ (k / c₂ + k / c₁) = (-1 : ℝ) ^ (k % c₂ + k % c₁) := by
    intro k
    apply negOnePow_nat_eq_of_same_parity
    rcases h₁ with ⟨t₁, hc₁⟩
    rcases h₂ with ⟨t₂, hc₂⟩
    set q₁ := k / c₁
    set q₂ := k / c₂
    set r₁ := k % c₁
    set r₂ := k % c₂
    set A := t₁ * q₁
    set B := t₂ * q₂
    have hd₁ : 2 * A + q₁ + r₁ = k := by
      have h := Nat.div_add_mod k c₁
      have hmul : c₁ * q₁ = 2 * A + q₁ := by
        calc c₁ * q₁ = (2 * t₁ + 1) * q₁ := by rw [hc₁]
          _ = 2 * (t₁ * q₁) + q₁ := by ring
      change c₁ * q₁ + r₁ = k at h
      omega
    have hd₂ : 2 * B + q₂ + r₂ = k := by
      have h := Nat.div_add_mod k c₂
      have hmul : c₂ * q₂ = 2 * B + q₂ := by
        calc c₂ * q₂ = (2 * t₂ + 1) * q₂ := by rw [hc₂]
          _ = 2 * (t₂ * q₂) + q₂ := by ring
      change c₂ * q₂ + r₂ = k at h
      omega
    refine ⟨k - A - B, ?_⟩
    have haux : ∀ a b x₁ y₁ x₂ y₂ m : ℕ,
        2 * a + x₁ + y₁ = m → 2 * b + x₂ + y₂ = m →
        x₂ + x₁ + (y₂ + y₁) = (m - a - b) + (m - a - b) := by omega
    exact haux A B q₁ r₁ q₂ r₂ k hd₁ hd₂
  simp_rw [hpar]
  set g := Nat.gcd c₁ c₂
  set a₁ := c₁ / g
  set a₂ := c₂ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c₂ (by rcases h₁ with ⟨t, rfl⟩; omega)
  have hga₁ : g * a₁ = c₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left c₁ c₂)
  have hga₂ : g * a₂ = c₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right c₁ c₂)
  have hg_odd : Odd g := h₁.of_dvd_nat (Nat.gcd_dvd_left c₁ c₂)
  have ha₁_odd : Odd a₁ := h₁.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left c₁ c₂))
  have ha₂_odd : Odd a₂ := h₂.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right c₁ c₂))
  have ha₁_pos : 0 < a₁ := by rcases ha₁_odd with ⟨t, ht⟩; omega
  have ha₂_pos : 0 < a₂ := by rcases ha₂_odd with ⟨t, ht⟩; omega
  have hcop : Nat.Coprime a₁ a₂ := Nat.coprime_div_gcd_div_gcd hg_pos
  have hprod : c₁ * c₂ = g * (a₁ * a₂ * g) := by
    calc c₁ * c₂ = (g * a₁) * (g * a₂) := by rw [hga₁, hga₂]
      _ = g * (a₁ * a₂ * g) := by ring
  rw [hprod, sum_range_mul_eq g (a₁ * a₂ * g)]
  have hper : ∀ m ∈ range g, ∀ u ∈ range (a₁ * a₂ * g),
      (-1 : ℝ) ^ ((m * (a₁ * a₂ * g) + u) % c₂ + (m * (a₁ * a₂ * g) + u) % c₁) =
      (-1 : ℝ) ^ (u % c₂ + u % c₁) := by
    intro m _ u _
    have hdvd₁ : c₁ ∣ m * (a₁ * a₂ * g) := ⟨m * a₂, by rw [← hga₁]; ring⟩
    have hdvd₂ : c₂ ∣ m * (a₁ * a₂ * g) := ⟨m * a₁, by rw [← hga₂]; ring⟩
    rcases hdvd₁ with ⟨q₁, hq₁⟩
    rcases hdvd₂ with ⟨q₂, hq₂⟩
    rw [hq₂, Nat.mul_add_mod, ← hq₂, hq₁, Nat.mul_add_mod]
  have hstep1 :
      ∑ m ∈ range g, ∑ u ∈ range (a₁ * a₂ * g),
        (-1 : ℝ) ^ ((m * (a₁ * a₂ * g) + u) % c₂ + (m * (a₁ * a₂ * g) + u) % c₁) =
      (g : ℝ) * ∑ u ∈ range (a₁ * a₂ * g), (-1 : ℝ) ^ (u % c₂ + u % c₁) := by
    have : ∀ m ∈ range g,
        ∑ u ∈ range (a₁ * a₂ * g),
          (-1 : ℝ) ^ ((m * (a₁ * a₂ * g) + u) % c₂ + (m * (a₁ * a₂ * g) + u) % c₁) =
        ∑ u ∈ range (a₁ * a₂ * g), (-1 : ℝ) ^ (u % c₂ + u % c₁) :=
      fun m hm => Finset.sum_congr rfl (hper m hm)
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hstep1, sum_range_mul_eq (a₁ * a₂) g]
  have hstep2 : ∀ q ∈ range (a₁ * a₂), ∀ r ∈ range g,
      (-1 : ℝ) ^ ((q * g + r) % c₂ + (q * g + r) % c₁) =
      (-1 : ℝ) ^ (q % a₂) * (-1 : ℝ) ^ (q % a₁) := by
    intro q _ r hr
    simp only [mem_range] at hr
    have hmod : ∀ a : ℕ, 0 < a → (q * g + r) % (g * a) = (q % a) * g + r := by
      intro a ha
      have hdecomp : q * g + r = (g * a) * (q / a) + ((q % a) * g + r) := by
        have := Nat.div_add_mod q a
        calc q * g + r = (a * (q / a) + q % a) * g + r := by rw [this]
          _ = (g * a) * (q / a) + ((q % a) * g + r) := by ring
      have hlt : (q % a) * g + r < g * a := by
        have hqlt : q % a + 1 ≤ a := Nat.mod_lt q ha
        calc (q % a) * g + r < (q % a) * g + g := Nat.add_lt_add_left hr _
          _ = (q % a + 1) * g := by ring
          _ ≤ a * g := Nat.mul_le_mul_right g hqlt
          _ = g * a := mul_comm a g
      rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [← hga₁, ← hga₂, hmod a₂ ha₂_pos, hmod a₁ ha₁_pos, ← pow_add]
    apply negOnePow_nat_eq_of_same_parity
    rcases hg_odd with ⟨t, ht⟩
    rw [ht]
    refine ⟨(q % a₂ + q % a₁) * (t + 1) + r, ?_⟩
    ring
  have hstep3 :
      ∑ q ∈ range (a₁ * a₂), ∑ r ∈ range g,
        (-1 : ℝ) ^ ((q * g + r) % c₂ + (q * g + r) % c₁) =
      (g : ℝ) * ∑ q ∈ range (a₁ * a₂), (-1 : ℝ) ^ (q % a₂) * (-1 : ℝ) ^ (q % a₁) := by
    have : ∀ q ∈ range (a₁ * a₂),
        ∑ r ∈ range g, (-1 : ℝ) ^ ((q * g + r) % c₂ + (q * g + r) % c₁) =
        (g : ℝ) * ((-1 : ℝ) ^ (q % a₂) * (-1 : ℝ) ^ (q % a₁)) := by
      intro q hq
      rw [Finset.sum_congr rfl (hstep2 q hq), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
  rw [hstep3]
  have hcrt :
      ∑ q ∈ range (a₁ * a₂), (-1 : ℝ) ^ (q % a₂) * (-1 : ℝ) ^ (q % a₁) =
      (∑ s ∈ range a₂, (-1 : ℝ) ^ s) * (∑ r ∈ range a₁, (-1 : ℝ) ^ r) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun q _ => (q % a₂, q % a₁)) ?_ ?_ ?_ ?_
    · intro q _
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt q ha₂_pos),
                             mem_range.mpr (Nat.mod_lt q ha₁_pos)⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [mem_range] at hq₁ hq₂
      simp only [Prod.mk.injEq] at heq
      have hmod : q₁ ≡ q₂ [MOD a₁ * a₂] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.2, heq.1⟩
      change q₁ % (a₁ * a₂) = q₂ % (a₁ * a₂) at hmod
      rwa [Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] at hmod
    · intro p hp
      rcases p with ⟨s, r⟩
      rw [mem_product, mem_range, mem_range] at hp
      set cr := Nat.chineseRemainder hcop r s
      refine ⟨cr.val % (a₁ * a₂), mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos ha₁_pos ha₂_pos)), ?_⟩
      ext
      · dsimp only
        rw [Nat.mod_mod_of_dvd cr.val (dvd_mul_left a₂ a₁)]
        exact Eq.trans cr.property.2 (Nat.mod_eq_of_lt hp.1)
      · dsimp only
        rw [Nat.mod_mod_of_dvd cr.val (dvd_mul_right a₁ a₂)]
        exact Eq.trans cr.property.1 (Nat.mod_eq_of_lt hp.2)
    · intro _ _
      rfl
  rw [hcrt, sum_negOnePow_range_odd a₂ ha₂_odd, sum_negOnePow_range_odd a₁ ha₁_odd]
  ring

private lemma zpow_neg_one_odd_sub (a : ℕ) (ha : Odd a) (k : ℤ) :
    (-1 : ℝ) ^ ((a : ℤ) - 1 - k) = (-1 : ℝ) ^ k := by
  rcases ha with ⟨t, rfl⟩
  have hexp : ((2 * t + 1 : ℕ) : ℤ) - 1 - k = 2 * ((t : ℤ) - k) + k := by
    push_cast; ring
  rw [hexp, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul]
  norm_num

private lemma intervalIntegral_G_eq_sum (c₁ c₂ : ℕ) (h₁ : 0 < c₁) (h₂ : 0 < c₂) :
    IntervalIntegrable
      (fun ξ => (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) *
                (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ))) volume 0 (1 / 2) ∧
    ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ),
      (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) *
      (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ)) =
      (1 / (2 * ((c₁ * c₂ : ℕ) : ℝ))) * ∑ k ∈ range (c₁ * c₂), (-1 : ℝ) ^ (k / c₂ + k / c₁) := by
  let G : ℝ → ℝ := fun ξ =>
    (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) * (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ))
  let M : ℕ := c₁ * c₂
  have hM_pos : 0 < M := Nat.mul_pos h₁ h₂
  let pt : ℕ → ℝ := fun k => (k : ℝ) / (2 * (M : ℝ))
  have hcell : ∀ k < M,
      IntervalIntegrable G volume (pt k) (pt (k + 1)) ∧
      ∫ ξ in pt k..pt (k + 1), G ξ =
        (1 / (2 * (M : ℝ))) * (-1 : ℝ) ^ (k / c₂ + k / c₁) := by
    intro k _
    have hle : pt k ≤ pt (k + 1) := by
      dsimp only [pt]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)
    have hae : G =ᵐ[volume.restrict (Set.uIoc (pt k) (pt (k + 1)))]
        (fun _ => (-1 : ℝ) ^ (k / c₂ + k / c₁)) := by
      change ∀ᵐ _ ∂_, _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ pt (k + 1)} = 0)] with ξ hne hmem
      rw [Set.uIoc_of_le hle] at hmem
      have hlt : ξ < pt (k + 1) := lt_of_le_of_ne hmem.2 hne
      have hgt : pt k < ξ := hmem.1
      have hfl : ∀ a b : ℕ, 0 < a → 0 < b → a * b = M →
          Int.floor (2 * (a : ℝ) * ξ) = ((k / b : ℕ) : ℤ) := by
        intro a b ha hb hab
        rw [Int.floor_eq_iff]
        have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
        have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
        have hM_eq : (M : ℝ) = (a : ℝ) * (b : ℝ) := by exact_mod_cast hab.symm
        have hlo : (k : ℝ) / (b : ℝ) < 2 * (a : ℝ) * ξ := by
          dsimp only [pt] at hgt
          rw [hM_eq] at hgt
          have := mul_lt_mul_of_pos_left hgt (show (0 : ℝ) < 2 * (a : ℝ) by positivity)
          have hsimp : 2 * (a : ℝ) * ((k : ℝ) / (2 * ((a : ℝ) * (b : ℝ)))) = (k : ℝ) / (b : ℝ) := by
            field_simp [ne_of_gt haR, ne_of_gt hbR]
          linarith
        have hhi : 2 * (a : ℝ) * ξ < ((k + 1 : ℕ) : ℝ) / (b : ℝ) := by
          dsimp only [pt] at hlt
          rw [hM_eq] at hlt
          have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 2 * (a : ℝ) by positivity)
          have hsimp : 2 * (a : ℝ) * (((k + 1 : ℕ) : ℝ) / (2 * ((a : ℝ) * (b : ℝ)))) =
              ((k + 1 : ℕ) : ℝ) / (b : ℝ) := by
            field_simp [ne_of_gt haR, ne_of_gt hbR]
          linarith
        have hdiv_lo : ((k / b : ℕ) : ℝ) ≤ (k : ℝ) / (b : ℝ) := by
          rw [le_div_iff₀ hbR]
          exact_mod_cast Nat.div_mul_le_self k b
        have hdiv_hi : ((k + 1 : ℕ) : ℝ) / (b : ℝ) ≤ ((k / b : ℕ) : ℝ) + 1 := by
          rw [div_le_iff₀ hbR]
          have hnat : k + 1 ≤ (k / b + 1) * b := by
            have := Nat.div_add_mod k b
            have hmod : k % b < b := Nat.mod_lt k hb
            nlinarith
          have hcast : ((k + 1 : ℕ) : ℝ) ≤ (((k / b + 1) * b : ℕ) : ℝ) := by exact_mod_cast hnat
          push_cast at hcast ⊢
          linarith
        push_cast
        exact ⟨le_of_lt (lt_of_le_of_lt hdiv_lo hlo), lt_of_lt_of_le hhi hdiv_hi⟩
      dsimp only [G]
      rw [hfl c₁ c₂ h₁ h₂ rfl, hfl c₂ c₁ h₂ h₁ (mul_comm c₂ c₁), zpow_natCast, zpow_natCast, ← pow_add]
    have hint : IntervalIntegrable G volume (pt k) (pt (k + 1)) :=
      intervalIntegrable_const.congr_ae hae.symm
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_restrict_iff' measurableSet_uIoc |>.mp hae),
        intervalIntegral.integral_const, smul_eq_mul]
    have hlen : pt (k + 1) - pt k = 1 / (2 * (M : ℝ)) := by
      dsimp only [pt]; push_cast; ring
    rw [hlen]
  have hint_all : ∀ n ≤ M, IntervalIntegrable G volume (pt 0) (pt n) := by
    intro n hn
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ n ih => exact (ih (by omega)).trans (hcell n (by omega)).1
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hptM : pt M = 1 / 2 := by
    dsimp only [pt]
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hM_pos)
    field_simp [hM0]
  refine ⟨by simpa [hpt0, hptM] using hint_all M le_rfl, ?_⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := M)
    (fun k hk => (hcell k hk).1)
  rw [hpt0, hptM] at hsum
  rw [← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => (hcell k (mem_range.mp hk)).2

private lemma intervalIntegral_G_half (c₁ c₂ : ℕ) (h₁ : Odd c₁) (h₂ : Odd c₂) :
    ∫ ξ in (0 : ℝ)..(1 / 2 : ℝ),
      (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) *
      (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ)) =
    2 * ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ),
      (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) *
      (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ)) := by
  let G : ℝ → ℝ := fun ξ =>
    (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) * (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ))
  have hc₁ : 0 < c₁ := by rcases h₁ with ⟨t, rfl⟩; omega
  have hc₂ : 0 < c₂ := by rcases h₂ with ⟨t, rfl⟩; omega
  have hint_full : IntervalIntegrable G volume 0 (1 / 2) :=
    (intervalIntegral_G_eq_sum c₁ c₂ hc₁ hc₂).1
  have hint1 : IntervalIntegrable G volume 0 (1 / 4) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)))
  have hint2 : IntervalIntegrable G volume (1 / 4) (1 / 2) :=
    hint_full.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)) Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hsymm : ∫ ξ in (1 / 4 : ℝ)..(1 / 2 : ℝ), G ξ = ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), G ξ := by
    have hcomp := intervalIntegral.integral_comp_sub_left G (1 / 2 : ℝ) (a := 1 / 4) (b := 1 / 2)
    have hnorm : (1 / 2 : ℝ) - 1 / 2 = 0 ∧ (1 / 2 : ℝ) - 1 / 4 = 1 / 4 := by norm_num
    rw [hnorm.1, hnorm.2] at hcomp
    rw [← hcomp]
    let Bad : Finset ℝ :=
      (Icc 0 c₁).image (fun (k : ℕ) => (k : ℝ) / (2 * (c₁ : ℝ))) ∪
      (Icc 0 c₂).image (fun (k : ℕ) => (k : ℝ) / (2 * (c₂ : ℝ)))
    have hbad_zero : volume (Bad : Set ℝ) = 0 := Bad.finite_toSet.measure_zero volume
    apply intervalIntegral.integral_congr_ae
    filter_upwards [MeasureTheory.ae_iff.mpr (by simpa using hbad_zero : volume {x : ℝ | ¬ x ∉ (Bad : Set ℝ)} = 0)] with ξ hnotbad hmem
    rw [Set.uIoc_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)] at hmem
    have hflip : ∀ c : ℕ, Odd c →
        (∀ k ∈ Icc 0 c, ξ ≠ (k : ℝ) / (2 * (c : ℝ))) →
        (-1 : ℝ) ^ (Int.floor (2 * (c : ℝ) * (1 / 2 - ξ))) =
        (-1 : ℝ) ^ (Int.floor (2 * (c : ℝ) * ξ)) := by
      intro c hc_odd hne_c
      have hc_pos : 0 < c := by rcases hc_odd with ⟨t, rfl⟩; omega
      have hnot_int : ∀ z : ℤ, 2 * (c : ℝ) * ξ ≠ (z : ℝ) := by
        intro z hz
        have hξ_pos : (0 : ℝ) < ξ := by linarith [hmem.1]
        have hlo : (0 : ℝ) < 2 * (c : ℝ) * ξ := by positivity
        have hhi : 2 * (c : ℝ) * ξ ≤ (c : ℝ) := by
          have := mul_le_mul_of_nonneg_left hmem.2 (show (0 : ℝ) ≤ 2 * (c : ℝ) by positivity)
          linarith
        have hz0 : 0 ≤ z := by
          have : (0 : ℝ) < (z : ℝ) := by linarith
          exact_mod_cast le_of_lt this
        have hzc : z ≤ (c : ℤ) := by
          have : (z : ℝ) ≤ (c : ℝ) := by linarith
          exact_mod_cast this
        lift z to ℕ using hz0
        have hz_mem : z ∈ Icc 0 c := mem_Icc.mpr ⟨Nat.zero_le z, by exact_mod_cast hzc⟩
        apply hne_c z hz_mem
        have h2c : (2 * (c : ℝ)) ≠ 0 := by positivity
        rw [eq_div_iff h2c]
        simpa [mul_comm] using hz
      have hneg_fl : Int.floor (-(2 * (c : ℝ) * ξ)) = -Int.floor (2 * (c : ℝ) * ξ) - 1 := by
        rw [Int.floor_eq_iff]
        have hlt1 : (Int.floor (2 * (c : ℝ) * ξ) : ℝ) < 2 * (c : ℝ) * ξ :=
          lt_of_le_of_ne (Int.floor_le _) (Ne.symm (hnot_int _))
        have hlt2 : 2 * (c : ℝ) * ξ < (Int.floor (2 * (c : ℝ) * ξ) : ℝ) + 1 :=
          Int.lt_floor_add_one _
        push_cast
        exact ⟨by linarith, by linarith⟩
      have harg : 2 * (c : ℝ) * (1 / 2 - ξ) = ((c : ℤ) : ℝ) + (-(2 * (c : ℝ) * ξ)) := by
        push_cast; ring
      rw [harg, Int.floor_intCast_add, hneg_fl]
      have hsub : (c : ℤ) + (-Int.floor (2 * (c : ℝ) * ξ) - 1) =
          (c : ℤ) - 1 - Int.floor (2 * (c : ℝ) * ξ) := by ring
      rw [hsub]
      exact zpow_neg_one_odd_sub c hc_odd _
    have hne1 : ∀ k ∈ Icc 0 c₁, ξ ≠ (k : ℝ) / (2 * (c₁ : ℝ)) := by
      intro k hk heq
      apply hnotbad
      simp only [Bad, Finset.mem_coe, mem_union, mem_image]
      exact Or.inl ⟨k, hk, heq.symm⟩
    have hne2 : ∀ k ∈ Icc 0 c₂, ξ ≠ (k : ℝ) / (2 * (c₂ : ℝ)) := by
      intro k hk heq
      apply hnotbad
      simp only [Bad, Finset.mem_coe, mem_union, mem_image]
      exact Or.inr ⟨k, hk, heq.symm⟩
    dsimp only [G]
    rw [hflip c₁ h₁ hne1, hflip c₂ h₂ hne2]
  rw [hsymm, two_mul]

/-- Lema de Cuasi-Ortogonalidad Geométrica en [0, 1/4] (núcleo de Smith-Jordan). -/
theorem rademacher_inner_product (c₁ c₂ : ℕ) (h₁ : Odd c₁) (h₂ : Odd c₂) :
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), sRad (2 * (c₁ : ℝ) * ξ) * sRad (2 * (c₂ : ℝ) * ξ) =
      (1 / 16 : ℝ) * ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ))) := by
  have hc₁ : 0 < c₁ := by rcases h₁ with ⟨t, rfl⟩; omega
  have hc₂ : 0 < c₂ := by rcases h₂ with ⟨t, rfl⟩; omega
  have hfactor : ∀ ξ : ℝ,
      sRad (2 * (c₁ : ℝ) * ξ) * sRad (2 * (c₂ : ℝ) * ξ) =
      (1 / 4 : ℝ) * ((-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) *
                     (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ))) := by
    intro ξ; unfold sRad; ring
  simp_rw [hfactor]
  rw [intervalIntegral.integral_const_mul]
  have hhalf := intervalIntegral_G_half c₁ c₂ h₁ h₂
  have hsum := (intervalIntegral_G_eq_sum c₁ c₂ hc₁ hc₂).2
  rw [sum_negOnePow_div_eq_gcd_sq c₁ c₂ h₁ h₂] at hsum
  have hquarter :
      ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ),
        (-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) *
        (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ)) =
      (1 / 4 : ℝ) * ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ))) := by
    have hM : ((c₁ * c₂ : ℕ) : ℝ) = (c₁ : ℝ) * (c₂ : ℝ) := Nat.cast_mul c₁ c₂
    rw [hM, hhalf] at hsum
    have hEq : 1 / (2 * ((c₁ : ℝ) * (c₂ : ℝ))) * (Nat.gcd c₁ c₂ : ℝ) ^ 2 =
        2 * ((1 / 4 : ℝ) * ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ)))) := by ring
    linarith
  rw [hquarter]
  ring

private lemma sum_divisors_jordanJ2 (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, jordanJ2 d = (n : ℤ) ^ 2 := by
  unfold jordanJ2
  rw [← Finset.sum_sigma (f := fun p : Σ _ : ℕ, ℕ => (μ (p.1 / p.2) : ℤ) * (p.2 : ℤ) ^ 2)]
  have hbij :
      ∑ p ∈ n.divisors.sigma (fun d => d.divisors), (μ (p.1 / p.2) : ℤ) * (p.2 : ℤ) ^ 2 =
      ∑ q ∈ n.divisors.sigma (fun k => (n / k).divisors), (μ q.2 : ℤ) * (q.1 : ℤ) ^ 2 := by
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hd_n, hn0⟩, ⟨hk_d, hd0⟩⟩
      have hk_n : p.2 ∣ n := dvd_trans hk_d hd_n
      have hk_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hk_n (by omega)
      have hdiv_pos : 0 < n / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hk_n) hk_pos
      refine ⟨⟨hk_n, hn0⟩, ⟨?_, ne_of_gt hdiv_pos⟩⟩
      rcases hd_n with ⟨r, hr⟩
      rcases hk_d with ⟨q, hq⟩
      refine ⟨r, ?_⟩
      have h1 : p.1 / p.2 = q := by rw [hq, Nat.mul_div_cancel_left q hk_pos]
      have h2 : n / p.2 = q * r := by
        rw [hr, hq, mul_assoc, Nat.mul_div_cancel_left (q * r) hk_pos]
      rw [h1, h2]
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨d₁, k₁⟩; rcases p₂ with ⟨d₂, k₂⟩
      simp only [mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨rfl, hdiv⟩
      have hd : d₁ = d₂ := by
        rw [← Nat.mul_div_cancel' hp₁.2.1, ← Nat.mul_div_cancel' hp₂.2.1, hdiv]
      subst hd; rfl
    · intro q hq
      simp only [mem_sigma, Nat.mem_divisors] at hq
      rcases q with ⟨k, r⟩
      rcases hq with ⟨⟨hk_n, hn0⟩, ⟨hr_nk, _⟩⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_n (by omega)
      have hr_pos : 0 < r :=
        Nat.pos_of_dvd_of_pos hr_nk (Nat.div_pos (Nat.le_of_dvd (by omega) hk_n) hk_pos)
      refine ⟨⟨k * r, k⟩, ?_, ?_⟩
      · simp only [mem_sigma, Nat.mem_divisors]
        refine ⟨⟨?_, hn0⟩, ⟨dvd_mul_right k r, ne_of_gt (Nat.mul_pos hk_pos hr_pos)⟩⟩
        rcases hr_nk with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        calc n = k * (n / k) := (Nat.mul_div_cancel' hk_n).symm
          _ = k * (r * t) := by rw [ht]
          _ = k * r * t := by ring
      · simp [Nat.mul_div_cancel_left r hk_pos]
    · intro _ _
      rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ k ∈ n.divisors,
      ∑ r ∈ (n / k).divisors, (μ r : ℤ) * (k : ℤ) ^ 2 = if k = n then (n : ℤ) ^ 2 else 0 := by
    intro k hk
    simp only [Nat.mem_divisors] at hk
    rw [← Finset.sum_mul]
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk.1 (by omega)
    have hnk_pos : 1 ≤ n / k := Nat.div_pos (Nat.le_of_dvd (by omega) hk.1) hk_pos
    rw [sum_divisors_moebius_int (n / k) hnk_pos]
    have hiff : n / k = 1 ↔ k = n := by
      constructor
      · intro h
        have := Nat.mul_div_cancel' hk.1
        rw [h, mul_one] at this; exact this
      · rintro rfl; exact Nat.div_self (by omega)
    simp only [hiff]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hmem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  simp [hmem]

private def sqArith : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else (n : ℤ) ^ 2
  map_zero' := rfl

private lemma isMultiplicative_sqArith : sqArith.IsMultiplicative := by
  constructor
  · simp [sqArith]
  · intro m n _
    by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [sqArith, hm, hn, mul_pow]

private lemma jordanJ2_eq_conv (d : ℕ) (hd : 1 ≤ d) :
    jordanJ2 d = ((μ : ArithmeticFunction ℤ) * sqArith) d := by
  unfold jordanJ2
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_bij (fun k _ => (d / k, k)) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Nat.mem_divisors] at hk
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Nat.div_mul_cancel hk.1, hk.2⟩
  · intro _ _ _ _ heq
    exact (Prod.mk.inj heq).2
  · intro p hp
    rw [Nat.mem_divisorsAntidiagonal] at hp
    have hp2_pos : 0 < p.2 := by
      by_contra h0
      have : p.2 = 0 := by omega
      rw [this, mul_zero] at hp
      exact hp.2 hp.1.symm
    refine ⟨p.2, Nat.mem_divisors.mpr ⟨⟨p.1, by rw [mul_comm, hp.1]⟩, hp.2⟩, ?_⟩
    ext
    · dsimp; rw [← hp.1, Nat.mul_div_cancel p.1 hp2_pos]
    · rfl
  · intro k hk
    have hk0 : k ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hk).1 (by omega))
    simp [sqArith, hk0]

private lemma jordanJ2_prime_pow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    jordanJ2 (p ^ k) = ((p ^ k : ℕ) : ℤ) ^ 2 - ((p ^ (k - 1) : ℕ) : ℤ) ^ 2 := by
  unfold jordanJ2
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hk_eq : k = (k - 1) + 1 := by omega
  rw [Finset.sum_range_succ]
  have htop : (μ (p ^ k / p ^ k) : ℤ) * ((p ^ k : ℕ) : ℤ) ^ 2 = ((p ^ k : ℕ) : ℤ) ^ 2 := by
    rw [Nat.div_self (pow_pos hp.pos k)]; simp
  rw [htop, hk_eq, Finset.sum_range_succ]
  have hmid : (μ (p ^ ((k - 1) + 1) / p ^ (k - 1)) : ℤ) * ((p ^ (k - 1) : ℕ) : ℤ) ^ 2 =
      -((p ^ (k - 1) : ℕ) : ℤ) ^ 2 := by
    rw [pow_succ, Nat.mul_div_cancel_left p (pow_pos hp.pos (k - 1)),
        ArithmeticFunction.moebius_apply_prime hp]
    ring
  rw [hmid]
  have hrest :
      ∑ i ∈ range (k - 1), (μ (p ^ ((k - 1) + 1) / p ^ i) : ℤ) * ((p ^ i : ℕ) : ℤ) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    simp only [mem_range] at hi
    have hdiv : p ^ ((k - 1) + 1) / p ^ i = p ^ ((k - 1) + 1 - i) :=
      Nat.pow_div (by omega) hp.pos
    rw [hdiv]
    have hnsq : ¬ Squarefree (p ^ ((k - 1) + 1 - i)) := by
      intro hsf
      have hdvd : p * p ∣ p ^ ((k - 1) + 1 - i) := by
        have h2 : 2 ≤ (k - 1) + 1 - i := by omega
        calc p * p = p ^ 2 := (sq p).symm
          _ ∣ p ^ ((k - 1) + 1 - i) := Nat.pow_dvd_pow p h2
      have h1 := Nat.isUnit_iff.mp (hsf p hdvd)
      have h2 := hp.two_le
      omega
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
  rw [hrest, zero_add, ← hk_eq]
  ring

private lemma jordanJ2_bounds (d : ℕ) (hd : 1 ≤ d) :
    0 ≤ jordanJ2 d ∧ jordanJ2 d ≤ (d : ℤ) ^ 2 := by
  have hmain : ∀ n : ℕ, 1 ≤ n → 0 ≤ jordanJ2 n ∧ jordanJ2 n ≤ (n : ℤ) ^ 2 := by
    intro n
    refine Nat.recOnPosPrimePosCoprime
      (motive := fun m => 1 ≤ m → 0 ≤ jordanJ2 m ∧ jordanJ2 m ≤ (m : ℤ) ^ 2) ?_ ?_ ?_ ?_ n
    · intro p k hp hk _
      rw [jordanJ2_prime_pow hp hk]
      have hle : p ^ (k - 1) ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
      have hsq : ((p ^ (k - 1) : ℕ) : ℤ) ^ 2 ≤ ((p ^ k : ℕ) : ℤ) ^ 2 := by
        nlinarith [show ((p ^ (k - 1) : ℕ) : ℤ) ≤ ((p ^ k : ℕ) : ℤ) by exact_mod_cast hle]
      exact ⟨by linarith, by nlinarith⟩
    · intro h0; omega
    · intro _; unfold jordanJ2; norm_num
    · intro a b ha hb hcop iha ihb _
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      rcases iha ha1 with ⟨ha0, ha2⟩
      rcases ihb hb1 with ⟨hb0, hb2⟩
      have hmul : jordanJ2 (a * b) = jordanJ2 a * jordanJ2 b := by
        rw [jordanJ2_eq_conv (a * b) (Nat.mul_pos ha1 hb1),
            jordanJ2_eq_conv a ha1, jordanJ2_eq_conv b hb1]
        exact (ArithmeticFunction.isMultiplicative_moebius.mul isMultiplicative_sqArith).map_mul_of_coprime hcop
      rw [hmul, Nat.cast_mul, mul_pow]
      exact ⟨mul_nonneg ha0 hb0, mul_le_mul ha2 hb2 hb0 (by positivity)⟩
  exact hmain d hd

private lemma smith_jordan_quad_identity (M : ℕ) (S : Finset ℕ)
    (hS : ∀ c ∈ S, 1 ≤ c ∧ c ≤ M ∧ Odd c) (w : ℕ → ℝ) :
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (∑ c ∈ S, sRad (2 * (c : ℝ) * ξ) * w c) ^ 2 =
      (1 / 16 : ℝ) * ∑ d ∈ (Icc 1 M).filter Odd,
        ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) *
          (∑ a ∈ (Icc 1 (M / d)).filter (fun a => d * a ∈ S), w (d * a) / (a : ℝ)) ^ 2 := by
  have hint_pair : ∀ c₁ ∈ S, ∀ c₂ ∈ S,
      IntervalIntegrable (fun ξ => (sRad (2 * (c₁ : ℝ) * ξ) * w c₁) * (sRad (2 * (c₂ : ℝ) * ξ) * w c₂))
        volume 0 (1 / 4) := by
    intro c₁ hc₁ c₂ hc₂
    have h1 : 0 < c₁ := (hS c₁ hc₁).1
    have h2 : 0 < c₂ := (hS c₂ hc₂).1
    have hsub : Set.uIcc (0 : ℝ) (1 / 4) ⊆ Set.uIcc 0 (1 / 2) :=
      Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩))
    have hG := (intervalIntegral_G_eq_sum c₁ c₂ h1 h2).1.mono_set hsub
    have hEq : (fun ξ => (sRad (2 * (c₁ : ℝ) * ξ) * w c₁) * (sRad (2 * (c₂ : ℝ) * ξ) * w c₂)) =
        fun ξ => ((1 / 4 : ℝ) * w c₁ * w c₂) *
          ((-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) * (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ))) := by
      ext ξ; unfold sRad; ring
    rw [hEq]
    exact hG.const_mul _
  have hsq : ∀ ξ : ℝ, (∑ c ∈ S, sRad (2 * (c : ℝ) * ξ) * w c) ^ 2 =
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, (sRad (2 * (c₁ : ℝ) * ξ) * w c₁) * (sRad (2 * (c₂ : ℝ) * ξ) * w c₂) := by
    intro ξ; rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]
  rw [integral_finset_sum' S _
    (fun c₁ hc₁ => intervalIntegrable_finset_sum' S _ (fun c₂ hc₂ => hint_pair c₁ hc₁ c₂ hc₂))]
  have hstep1 :
      ∑ c₁ ∈ S, ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ),
        ∑ c₂ ∈ S, (sRad (2 * (c₁ : ℝ) * ξ) * w c₁) * (sRad (2 * (c₂ : ℝ) * ξ) * w c₂) =
      (1 / 16 : ℝ) * ∑ c₁ ∈ S, ∑ c₂ ∈ S,
        ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₁ hc₁ => ?_
    rw [integral_finset_sum' S _ (fun c₂ hc₂ => hint_pair c₁ hc₁ c₂ hc₂), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c₂ hc₂ => ?_
    have hre : (fun ξ => (sRad (2 * (c₁ : ℝ) * ξ) * w c₁) * (sRad (2 * (c₂ : ℝ) * ξ) * w c₂)) =
        fun ξ => (w c₁ * w c₂) * (sRad (2 * (c₁ : ℝ) * ξ) * sRad (2 * (c₂ : ℝ) * ξ)) := by
      ext ξ; ring
    rw [hre, intervalIntegral.integral_const_mul,
        rademacher_inner_product c₁ c₂ (hS c₁ hc₁).2.2 (hS c₂ hc₂).2.2]
    ring
  rw [hstep1]
  congr 1
  have hgcd_exp : ∀ c₁ ∈ S, ∀ c₂ ∈ S,
      ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) =
      ∑ d ∈ (Icc 1 M).filter Odd,
        if d ∣ c₁ ∧ d ∣ c₂ then ((jordanJ2 d : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) else 0 := by
    intro c₁ hc₁ c₂ hc₂
    have hg_pos : 1 ≤ Nat.gcd c₁ c₂ := Nat.gcd_pos_of_pos_left c₂ (hS c₁ hc₁).1
    have hsumJ : (Nat.gcd c₁ c₂ : ℝ) ^ 2 = ∑ d ∈ (Nat.gcd c₁ c₂).divisors, (jordanJ2 d : ℝ) := by
      exact_mod_cast (sum_divisors_jordanJ2 (Nat.gcd c₁ c₂) hg_pos).symm
    rw [hsumJ, Finset.sum_div, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hd1, hd2⟩, _⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd1 (hS c₁ hc₁).1,
               le_trans (Nat.le_of_dvd (hS c₁ hc₁).1 hd1) (hS c₁ hc₁).2.1⟩,
              (hS c₁ hc₁).2.2.of_dvd_nat hd1⟩, ⟨hd1, hd2⟩⟩
    · rintro ⟨_, ⟨hd1, hd2⟩⟩
      exact ⟨⟨hd1, hd2⟩, ne_of_gt hg_pos⟩
  have hswap :
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) =
      ∑ d ∈ (Icc 1 M).filter Odd,
        ∑ c₁ ∈ S, ∑ c₂ ∈ S,
          if d ∣ c₁ ∧ d ∣ c₂ then ((jordanJ2 d : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) else 0 := by
    calc
      ∑ c₁ ∈ S, ∑ c₂ ∈ S, ((Nat.gcd c₁ c₂ : ℝ) ^ 2 / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂)
          = ∑ c₁ ∈ S, ∑ c₂ ∈ S, ∑ d ∈ (Icc 1 M).filter Odd,
              if d ∣ c₁ ∧ d ∣ c₂ then ((jordanJ2 d : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) else 0 :=
            Finset.sum_congr rfl fun c₁ hc₁ => Finset.sum_congr rfl fun c₂ hc₂ => hgcd_exp c₁ hc₁ c₂ hc₂
      _ = ∑ c₁ ∈ S, ∑ d ∈ (Icc 1 M).filter Odd, ∑ c₂ ∈ S,
            if d ∣ c₁ ∧ d ∣ c₂ then ((jordanJ2 d : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mem_filter, mem_Icc] at hd
  have hd_pos : 0 < d := by omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hd_pos)
  set Ad := (Icc 1 (M / d)).filter (fun a => d * a ∈ S)
  rw [sq (∑ a ∈ Ad, w (d * a) / (a : ℝ)), Finset.sum_mul_sum, Finset.mul_sum]
  have h1 :
      ∑ c₁ ∈ S, ∑ c₂ ∈ S,
        (if d ∣ c₁ ∧ d ∣ c₂ then ((jordanJ2 d : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) else 0) =
      ∑ c₁ ∈ S.filter (fun c => d ∣ c), ∑ c₂ ∈ S.filter (fun c => d ∣ c),
        ((jordanJ2 d : ℝ) / ((c₁ : ℝ) * (c₂ : ℝ))) * (w c₁ * w c₂) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    by_cases h1d : d ∣ c₁
    · simp only [h1d, true_and, ↓reduceIte, Finset.sum_filter]
    · simp only [h1d, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [h1]
  have hbij_d : ∀ f : ℕ → ℝ,
      ∑ c ∈ S.filter (fun c => d ∣ c), f c = ∑ a ∈ Ad, f (d * a) := by
    intro f
    refine (Finset.sum_bij (fun a _ => d * a) ?_ ?_ ?_ ?_).symm
    · intro a ha
      simp only [Ad, mem_filter, mem_Icc] at ha ⊢
      exact ⟨ha.2, dvd_mul_right d a⟩
    · intro a₁ _ a₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd_pos heq
    · intro c hc
      simp only [mem_filter] at hc
      rcases hc.2 with ⟨a, rfl⟩
      have ha1 : 1 ≤ a := by
        have hda := (hS (d * a) hc.1).1
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0, mul_zero] at hda
        omega
      have ha2 : a ≤ M / d :=
        (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact (hS (d * a) hc.1).2.1)
      exact ⟨a, by simp only [Ad, mem_filter, mem_Icc]; exact ⟨⟨ha1, ha2⟩, hc.1⟩, rfl⟩
    · intro _ _; rfl
  rw [hbij_d]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [hbij_d, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  push_cast
  field_simp [hd_ne]

private lemma harmonic_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ Icc 1 n, (1 / (d : ℝ)) ≤ Real.log (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1R : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
        rw [Real.log_div (ne_of_gt hmR) (ne_of_gt hm1R)] at hlog
        have hcalc : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
          rw [div_sub_one (ne_of_gt hm1R)]
          push_cast
          ring
        linarith
      linarith [ih hm1]

/-- Teorema de Contracción de Ecos (Preprint VII). -/
theorem smith_jordan_echo_bound (N : ℕ) (A : ℝ) (hA : 0 < A)
    (hind : ∀ y : ℕ, 1 ≤ y → y ≤ N / 3 → |(B y : ℝ)| ≤ A * (y : ℝ) ^ (1 / 2 : ℝ)) :
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (ZEcho N ξ) ^ 2 ≤
      A ^ 2 * (N : ℝ) * (Real.log (N : ℝ) + 2) := by
  by_cases hN : N = 0
  · subst hN
    have hZ0 : ∀ ξ, ZEcho 0 ξ = 0 := fun ξ => by unfold ZEcho; simp
    simp [hZ0]
  have hN1 : 1 ≤ N := by omega
  unfold ZEcho
  set S := (Icc 3 (N / 3)).filter Odd
  have hS : ∀ c ∈ S, 1 ≤ c ∧ c ≤ N / 3 ∧ Odd c := by
    intro c hc; simp only [S, mem_filter, mem_Icc] at hc; exact ⟨by omega, hc.1.2, hc.2⟩
  rw [smith_jordan_quad_identity (N / 3) S hS (fun c => (B (N / c) : ℝ))]
  have hsum_odd_rpow : ∀ T : Finset ℕ, (∀ a ∈ T, Odd a) →
      ∑ a ∈ T, ((a : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
    intro T hT
    rw [← Finset.sum_filter_add_sum_filter_not T (fun a => a = 1)]
    have h1_le : ∑ a ∈ T.filter (fun a => a = 1), ((a : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 1 := by
      by_cases h1 : 1 ∈ T
      · have heq : T.filter (fun a => a = 1) = {1} := by
          ext x; simp only [mem_filter, mem_singleton]; exact ⟨fun h => h.2, fun h => ⟨h ▸ h1, h⟩⟩
        rw [heq]; simp
      · have heq : T.filter (fun a => a = 1) = ∅ := by
          ext x; simp only [mem_filter, notMem_empty, iff_false, not_and]; rintro hx rfl; exact h1 hx
        rw [heq]; simp
    have h3_le : ∑ a ∈ T.filter (fun a => a ≠ 1), ((a : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 1 := by
      let f : ℕ → ℝ := fun k => ((2 * k + 3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
      have hsumm : Summable f := by
        have hpow : Summable (fun n : ℕ => ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          Real.summable_nat_rpow_inv.mpr (by norm_num)
        have hcomp : Summable (fun k : ℕ => (((2 * k + 3 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
          hpow.comp_injective (fun a b h => by omega)
        have hfeq : f = fun k : ℕ => (((2 * k + 3 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          ext k; dsimp only [f]; rw [Real.rpow_neg (by positivity)]
        exact hfeq ▸ hcomp
      set Kset := (T.filter (fun a => a ≠ 1)).image (fun a => (a - 3) / 2)
      have hmap :
          ∑ a ∈ T.filter (fun a => a ≠ 1), ((a : ℝ) ^ (-(3 / 2 : ℝ))) =
          ∑ k ∈ Kset, f k := by
        refine Finset.sum_bij (fun a _ => (a - 3) / 2) ?_ ?_ ?_ ?_
        · intro a ha; exact Finset.mem_image_of_mem _ ha
        · intro a₁ ha₁ a₂ ha₂ heq
          simp only [mem_filter] at ha₁ ha₂
          rcases hT a₁ ha₁.1 with ⟨t₁, rfl⟩
          rcases hT a₂ ha₂.1 with ⟨t₂, rfl⟩
          omega
        · intro k hk
          rcases Finset.mem_image.mp hk with ⟨a, ha, rfl⟩
          exact ⟨a, ha, rfl⟩
        · intro a ha
          simp only [mem_filter] at ha
          rcases hT a ha.1 with ⟨t, rfl⟩
          have ht : 1 ≤ t := by omega
          have hback : 2 * ((2 * t + 1 - 3) / 2) + 3 = 2 * t + 1 := by omega
          dsimp only [f]; rw [hback]
      rw [hmap]
      have hle_tsum : ∑ k ∈ Kset, f k ≤ ∑' k, f k :=
        hsumm.sum_le_tsum Kset (fun k _ => Real.rpow_nonneg (by positivity) _)
      exact le_trans hle_tsum (le_of_lt contraction_gamma_lt_one)
    linarith
  have hterm_le : ∀ d ∈ (Icc 1 (N / 3)).filter Odd,
      ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) *
        (∑ a ∈ (Icc 1 (N / 3 / d)).filter (fun a => d * a ∈ S), (B (N / (d * a)) : ℝ) / (a : ℝ)) ^ 2 ≤
      4 * A ^ 2 * (N : ℝ) * (1 / (d : ℝ)) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1.1
    have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hJ := jordanJ2_bounds d hd1
    have hJ1 : (jordanJ2 d : ℝ) / (d : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hJ.2
    set Ad := (Icc 1 (N / 3 / d)).filter (fun a => d * a ∈ S)
    have hAd_odd : ∀ a ∈ Ad, Odd a := by
      intro a ha
      simp only [Ad, S, mem_filter, mem_Icc] at ha
      exact ha.2.2.of_dvd_nat (dvd_mul_left a d)
    have hinner_abs :
        |∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)| ≤ 2 * A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) := by
      calc
        |∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)|
            ≤ ∑ a ∈ Ad, |(B (N / (d * a)) : ℝ) / (a : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Ad, (A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) * ((a : ℝ) ^ (-(3 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun a ha => ?_
            simp only [Ad, S, mem_filter, mem_Icc] at ha
            have ha1 : 1 ≤ a := ha.1.1
            have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
            have hy1 : 1 ≤ N / (d * a) := Nat.div_pos (by omega) (Nat.mul_pos hd1 ha1)
            have hy2 : N / (d * a) ≤ N / 3 := Nat.div_le_div_left ha.2.1.1 (by omega)
            rw [abs_div, abs_of_pos haR]
            have hB := hind (N / (d * a)) hy1 hy2
            have hcast : ((N / (d * a) : ℕ) : ℝ) ≤ (N : ℝ) / ((d : ℝ) * (a : ℝ)) := by
              rw [le_div_iff₀ (mul_pos hdR haR)]
              exact_mod_cast Nat.div_mul_le_self N (d * a)
            have hrpow_le : ((N / (d * a) : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
                ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
              have hdiv_eq : (N : ℝ) / ((d : ℝ) * (a : ℝ)) = ((N : ℝ) / (d : ℝ)) * (a : ℝ)⁻¹ := by
                field_simp [ne_of_gt hdR, ne_of_gt haR]
              calc
                ((N / (d * a) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
                    ≤ ((N : ℝ) / ((d : ℝ) * (a : ℝ))) ^ (1 / 2 : ℝ) :=
                      Real.rpow_le_rpow (by positivity) hcast (by norm_num)
                _ = ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) * ((a : ℝ)⁻¹) ^ (1 / 2 : ℝ) := by
                      rw [hdiv_eq, Real.mul_rpow (by positivity) (by positivity)]
                _ = ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)) := by
                      rw [Real.inv_rpow (le_of_lt haR), ← Real.rpow_neg (le_of_lt haR)]
            have ha_comb : (a : ℝ) ^ (-(1 / 2 : ℝ)) / (a : ℝ) = (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one (a : ℝ), ← Real.rpow_add haR]
              norm_num
            calc
              |(B (N / (d * a)) : ℝ)| / (a : ℝ)
                  ≤ (A * ((N / (d * a) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (a : ℝ) :=
                    div_le_div_of_nonneg_right hB (le_of_lt haR)
              _ ≤ (A * (((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (-(1 / 2 : ℝ)))) / (a : ℝ) :=
                    div_le_div_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hA)) (le_of_lt haR)
              _ = A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) * (a : ℝ) ^ (-(3 / 2 : ℝ)) := by
                    rw [mul_assoc, mul_div_assoc, mul_div_assoc, ha_comb, ← mul_assoc]
        _ = (A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) * ∑ a ∈ Ad, ((a : ℝ) ^ (-(3 / 2 : ℝ))) := by
            rw [← Finset.mul_sum]
        _ ≤ (A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (hsum_odd_rpow Ad hAd_odd) (by positivity)
        _ = 2 * A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ) := by ring
    have hsq_le :
        (∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)) ^ 2 ≤ 4 * A ^ 2 * ((N : ℝ) / (d : ℝ)) := by
      have h1 : (∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)) ^ 2 ≤
          (2 * A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by
        nlinarith [sq_abs (∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)),
                   abs_nonneg (∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)), hinner_abs]
      have hr2 : (((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) / (d : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      calc
        (∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)) ^ 2
            ≤ (2 * A * ((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := h1
        _ = 4 * A ^ 2 * (((N : ℝ) / (d : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 := by ring
        _ = 4 * A ^ 2 * ((N : ℝ) / (d : ℝ)) := by rw [hr2]
    calc
      ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) * (∑ a ∈ Ad, (B (N / (d * a)) : ℝ) / (a : ℝ)) ^ 2
          ≤ 1 * (4 * A ^ 2 * ((N : ℝ) / (d : ℝ))) :=
            mul_le_mul hJ1 hsq_le (sq_nonneg _) zero_le_one
      _ = 4 * A ^ 2 * (N : ℝ) * (1 / (d : ℝ)) := by ring
  have hsum_le := Finset.sum_le_sum hterm_le
  rw [← Finset.mul_sum] at hsum_le
  have hharm : ∑ d ∈ (Icc 1 (N / 3)).filter Odd, (1 / (d : ℝ)) ≤ Real.log (N : ℝ) + 1 := by
    have hsub : (Icc 1 (N / 3)).filter Odd ⊆ Icc 1 N := by
      intro d hd; simp only [mem_filter, mem_Icc] at hd ⊢; omega
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (harmonic_le_log_add_one N hN1)
  have hlog0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  calc
    (1 / 16 : ℝ) * ∑ d ∈ (Icc 1 (N / 3)).filter Odd,
        ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) *
          (∑ a ∈ (Icc 1 (N / 3 / d)).filter (fun a => d * a ∈ S), (B (N / (d * a)) : ℝ) / (a : ℝ)) ^ 2
        ≤ (1 / 16 : ℝ) * (4 * A ^ 2 * (N : ℝ) * ∑ d ∈ (Icc 1 (N / 3)).filter Odd, (1 / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ ≤ (1 / 16 : ℝ) * (4 * A ^ 2 * (N : ℝ) * (Real.log (N : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hharm (by positivity)) (by norm_num)
    _ ≤ A ^ 2 * (N : ℝ) * (Real.log (N : ℝ) + 2) := by
          have hAN : 0 ≤ A ^ 2 * (N : ℝ) := by positivity
          nlinarith [hAN, hlog0]

/-- Cota incondicional de la Zona Rápida: ∫₀^{1/4} ZFast(N, ξ)² dξ ≤ N / 16. -/
theorem zfast_energy_bound (N : ℕ) :
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (ZFast N ξ) ^ 2 ≤ (N : ℝ) / 16 := by
  unfold ZFast
  have hre : ∀ ξ, (∑ c ∈ (Ioc (N / 2) N).filter Odd, sRad (2 * (c : ℝ) * ξ)) ^ 2 =
      (∑ c ∈ (Ioc (N / 2) N).filter Odd, sRad (2 * (c : ℝ) * ξ) * (1 : ℝ)) ^ 2 := by
    intro ξ; simp
  simp_rw [hre]
  set S := (Ioc (N / 2) N).filter Odd
  have hS : ∀ c ∈ S, 1 ≤ c ∧ c ≤ N ∧ Odd c := by
    intro c hc; simp only [S, mem_filter, mem_Ioc] at hc; exact ⟨by omega, hc.1.2, hc.2⟩
  rw [smith_jordan_quad_identity N S hS (fun _ => (1 : ℝ))]
  have hterm : ∀ d ∈ (Icc 1 N).filter Odd,
      ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) *
        (∑ a ∈ (Icc 1 (N / d)).filter (fun a => d * a ∈ S), (1 : ℝ) / (a : ℝ)) ^ 2 ≤ 1 := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    have hd1 : 1 ≤ d := hd.1.1
    have hJ := jordanJ2_bounds d hd1
    have hJ1 : (jordanJ2 d : ℝ) / (d : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast hJ.2
    set Ad := (Icc 1 (N / d)).filter (fun a => d * a ∈ S)
    have hsub : Ad ⊆ Ioc (N / d / 2) (N / d) := by
      intro a ha
      simp only [Ad, S, mem_filter, mem_Icc, mem_Ioc] at ha ⊢
      refine ⟨?_, ha.1.2⟩
      rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul,
          Nat.div_lt_iff_lt_mul hd1, mul_comm]
      exact ha.2.1.1
    have hsum1 : ∑ a ∈ Ad, (1 : ℝ) / (a : ℝ) ≤ 1 := by
      set m : ℕ := N / d / 2 + 1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hle_m : ∀ a ∈ Ad, (1 : ℝ) / (a : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
        intro a ha
        have hmem := mem_Ioc.mp (hsub ha)
        have hma : (m : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show m ≤ a by omega)
        exact div_le_div_of_nonneg_left zero_le_one hm_pos hma
      have hcard : Ad.card ≤ m := by
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Ioc] at h1
        have h2 : ∀ q : ℕ, q - q / 2 ≤ q / 2 + 1 := by omega
        exact le_trans h1 (h2 (N / d))
      calc
        ∑ a ∈ Ad, (1 : ℝ) / (a : ℝ)
            ≤ ∑ _a ∈ Ad, (1 : ℝ) / (m : ℝ) := Finset.sum_le_sum hle_m
        _ = (Ad.card : ℝ) * ((1 : ℝ) / (m : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (m : ℝ) * ((1 : ℝ) / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ = 1 := by field_simp [ne_of_gt hm_pos]
    have hsum0 : 0 ≤ ∑ a ∈ Ad, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
    have hsq1 : (∑ a ∈ Ad, (1 : ℝ) / (a : ℝ)) ^ 2 ≤ 1 := by nlinarith
    calc
      ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) * (∑ a ∈ Ad, (1 : ℝ) / (a : ℝ)) ^ 2
          ≤ 1 * 1 := mul_le_mul hJ1 hsq1 (sq_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc
    (1 / 16 : ℝ) * ∑ d ∈ (Icc 1 N).filter Odd,
        ((jordanJ2 d : ℝ) / (d : ℝ) ^ 2) *
          (∑ a ∈ (Icc 1 (N / d)).filter (fun a => d * a ∈ S), (1 : ℝ) / (a : ℝ)) ^ 2
        ≤ (1 / 16 : ℝ) * ∑ _d ∈ (Icc 1 N).filter Odd, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
    _ = (1 / 16 : ℝ) * (((Icc 1 N).filter Odd).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ (1 / 16 : ℝ) * (N : ℝ) := by
          have hcard : ((Icc 1 N).filter Odd).card ≤ N := by
            calc ((Icc 1 N).filter Odd).card ≤ (Icc 1 N).card := Finset.card_filter_le _ _
              _ = N := by rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)
    _ = (N : ℝ) / 16 := by ring


/-- Lema de Adyacencia Unimodular: ε₁·ε₂ = (-1)^(j₂ m₁ - j₁ m₂) para m₁, m₂ impares. -/
theorem unimodular_sign_alternation (m₁ m₂ j₁ j₂ : ℤ)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂) :
    Int.negOnePow j₁ * Int.negOnePow j₂ = Int.negOnePow (j₂ * m₁ - j₁ * m₂) := by
  rw [← Int.negOnePow_add]
  have heven : Even ((j₁ + j₂) - (j₂ * m₁ - j₁ * m₂)) := by
    rcases hm₁ with ⟨k₁, rfl⟩
    rcases hm₂ with ⟨k₂, rfl⟩
    refine ⟨j₁ * (k₂ + 1) - j₂ * k₁, ?_⟩
    ring
  have hdecomp : j₁ + j₂ = (j₂ * m₁ - j₁ * m₂) + ((j₁ + j₂) - (j₂ * m₁ - j₁ * m₂)) := by ring
  rw [hdecomp, Int.negOnePow_add, Int.negOnePow_even _ heven, mul_one]

/-- Corolario: el contacto unimodular (Δ_k = 1) obliga a alternar de signo. -/
theorem unimodular_contact_forces_alternation (m₁ m₂ j₁ j₂ : ℤ)
    (hm₁ : Odd m₁) (hm₂ : Odd m₂) (hdet : j₂ * m₁ - j₁ * m₂ = 1) :
    Int.negOnePow j₁ * Int.negOnePow j₂ = -1 := by
  rw [unimodular_sign_alternation m₁ m₂ j₁ j₂ hm₁ hm₂, hdet]
  rfl

/-- Energía cuadrática del flujo en el primer cuadrante [0, 1/4]. -/
def QuadrantEnergy (N : ℕ) : ℝ :=
  ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (DeltaFlow N ξ) ^ 2

/-- Hipótesis de cota crítica de Mertens (equivalente a la Hipótesis de Riemann). -/
structure HypothesisMertens : Prop where
  bound : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
    |(B N : ℝ)| ≤ C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε)

/-- Hipótesis de energía cuadrática en el primer cuadrante (forma de Franel-Landau). -/
structure HypothesisQuadrantEnergy : Prop where
  bound : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
    QuadrantEnergy N ≤ C ^ 2 * (N : ℝ) ^ (1 + 2 * ε)

private lemma intervalIntegrable_sum_sRad_sq (S : Finset ℕ) (hS : ∀ c ∈ S, 0 < c) (w : ℕ → ℝ) :
    IntervalIntegrable (fun ξ => (∑ c ∈ S, sRad (2 * (c : ℝ) * ξ) * w c) ^ 2) volume 0 (1 / 4) := by
  have hsq : (fun ξ => (∑ c ∈ S, sRad (2 * (c : ℝ) * ξ) * w c) ^ 2) =
      fun ξ => ∑ c₁ ∈ S, ∑ c₂ ∈ S,
        ((1 / 4 : ℝ) * w c₁ * w c₂) *
          ((-1 : ℝ) ^ (Int.floor (2 * (c₁ : ℝ) * ξ)) * (-1 : ℝ) ^ (Int.floor (2 * (c₂ : ℝ) * ξ))) := by
    ext ξ; rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ => ?_
    unfold sRad; ring
  rw [hsq]
  refine intervalIntegrable_finset_sum' S _ fun c₁ hc₁ =>
    intervalIntegrable_finset_sum' S _ fun c₂ hc₂ => ?_
  exact ((intervalIntegral_G_eq_sum c₁ c₂ (hS c₁ hc₁) (hS c₂ hc₂)).1.mono_set
    (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨by norm_num, by norm_num⟩)))).const_mul _

/-- Dirección directa: `HypothesisMertens → QuadrantEnergy N ≤ C² N^(1 + 2ε)`. -/
theorem critical_mertens_and_franel_closure (h0 : HypothesisMertens) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      |(B N : ℝ)| ≤ C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) ∧
      QuadrantEnergy N ≤ C ^ 2 * (N : ℝ) ^ (1 + 2 * ε) := by
  intro ε hε
  obtain ⟨C₀, hC₀, hbound⟩ := h0.bound (ε / 2) (by linarith)
  set K : ℝ := 3 * (C₀ ^ 2 + 1 + C₀ ^ 2 * (1 / ε + 2))
  have hK_pos : 0 < K := by positivity
  set C : ℝ := max C₀ (Real.sqrt K)
  have hC_pos : 0 < C := lt_of_lt_of_le hC₀ (le_max_left _ _)
  refine ⟨C, hC_pos, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNR_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hBN : |(B N : ℝ)| ≤ C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
    calc
      |(B N : ℝ)| ≤ C₀ * (N : ℝ) ^ ((1 / 2 : ℝ) + ε / 2) := hbound N hN1
      _ ≤ C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
            mul_le_mul (le_max_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hNR_ge1 (by linarith))
              (by positivity) (le_of_lt hC_pos)
  refine ⟨hBN, ?_⟩
  unfold QuadrantEnergy
  have hdecomp_ae :
      (fun ξ => (DeltaFlow N ξ) ^ 2) ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) (1 / 4 : ℝ))]
      (fun ξ => 3 * (((1 / 2 : ℝ) * (B N : ℝ)) ^ 2 + (ZFast N ξ) ^ 2 + (ZEcho N ξ) ^ 2)) := by
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ (1 / 4 : ℝ)} = 0)] with ξ hne hmem
    have hlt : ξ < 1 / 4 := lt_of_le_of_ne hmem.2 hne
    rw [rademacher_pointwise_decomp N hN ξ hmem.1 hlt]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * (B N : ℝ) - ZFast N ξ),
               sq_nonneg ((1 / 2 : ℝ) * (B N : ℝ) - ZEcho N ξ),
               sq_nonneg (ZFast N ξ - ZEcho N ξ)]
  have hint_fast : IntervalIntegrable (fun ξ => (ZFast N ξ) ^ 2) volume 0 (1 / 4) := by
    have := intervalIntegrable_sum_sRad_sq ((Ioc (N / 2) N).filter Odd)
      (fun c hc => by simp only [mem_filter, mem_Ioc] at hc; omega) (fun _ => 1)
    simpa [ZFast] using this
  have hint_echo : IntervalIntegrable (fun ξ => (ZEcho N ξ) ^ 2) volume 0 (1 / 4) :=
    intervalIntegrable_sum_sRad_sq ((Icc 3 (N / 3)).filter Odd)
      (fun c hc => by simp only [mem_filter, mem_Icc] at hc; omega) (fun c => (B (N / c) : ℝ))
  have hint_delta : IntervalIntegrable (fun ξ => (DeltaFlow N ξ) ^ 2) volume 0 (1 / 4) := by
    have hEq_ae : (fun ξ => (DeltaFlow N ξ) ^ 2) =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) (1 / 4 : ℝ))]
        fun ξ => ((1 / 2 : ℝ) * (B N : ℝ) + ZFast N ξ + ZEcho N ξ) ^ 2 := by
      change ∀ᵐ _ ∂_, _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ (1 / 4 : ℝ)} = 0)] with ξ hne hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hmem
      rw [rademacher_pointwise_decomp N hN ξ (le_of_lt hmem.1) (lt_of_le_of_ne hmem.2 hne)]
    have hcomb : IntervalIntegrable (fun ξ => ((1 / 2 : ℝ) * (B N : ℝ) + ZFast N ξ + ZEcho N ξ) ^ 2)
        volume 0 (1 / 4) := by
      have h1 : IntervalIntegrable (fun ξ => (∑ c ∈ (Icc 1 N).filter Odd,
          sRad (2 * (c : ℝ) * ξ) * (if c = 1 then (B N : ℝ)
            else if c ≤ N / 3 then (B (N / c) : ℝ)
            else if N / 2 < c then 1 else 0)) ^ 2) volume 0 (1 / 4) :=
        intervalIntegrable_sum_sRad_sq ((Icc 1 N).filter Odd)
          (fun c hc => by simp only [mem_filter, mem_Icc] at hc; omega) _
      refine h1.congr_ae ?_
      change ∀ᵐ _ ∂_, _
      rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ (1 / 4 : ℝ)} = 0)] with ξ hne hmem
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hmem
      have hlt : ξ < 1 / 4 := lt_of_le_of_ne hmem.2 hne
      congr 1
      have h1mem : 1 ∈ (Icc 1 N).filter Odd := by
        simp only [mem_filter, mem_Icc]; exact ⟨⟨le_rfl, hN1⟩, odd_one⟩
      rw [← Finset.add_sum_erase _ _ h1mem]
      have hs1 : sRad (2 * ((1 : ℕ) : ℝ) * ξ) * (if (1 : ℕ) = 1 then (B N : ℝ)
          else if 1 ≤ N / 3 then (B (N / 1) : ℝ) else if N / 2 < 1 then 1 else 0) =
          (1 / 2 : ℝ) * (B N : ℝ) := by
        unfold sRad
        have hfl0 : Int.floor (2 * ((1 : ℕ) : ℝ) * ξ) = 0 :=
          Int.floor_eq_zero_iff.mpr ⟨by push_cast; linarith [hmem.1], by push_cast; linarith⟩
        rw [hfl0, zpow_zero, mul_one]
        simp
      rw [hs1]
      have herase : ((Icc 1 N).filter Odd).erase 1 = (Icc 3 N).filter Odd := by
        ext c; simp only [mem_erase, mem_filter, mem_Icc]
        constructor
        · rintro ⟨hc1, ⟨⟨_, h2⟩, ⟨t, rfl⟩⟩⟩; exact ⟨⟨by omega, h2⟩, ⟨t, rfl⟩⟩
        · rintro ⟨⟨h1, h2⟩, hodd⟩; exact ⟨by omega, ⟨⟨by omega, h2⟩, hodd⟩⟩
      rw [herase, ← Finset.sum_filter_add_sum_filter_not ((Icc 3 N).filter Odd) (fun c => c ≤ N / 3)]
      have hE : ∑ c ∈ ((Icc 3 N).filter Odd).filter (fun c => c ≤ N / 3),
          sRad (2 * (c : ℝ) * ξ) * (if c = 1 then (B N : ℝ)
            else if c ≤ N / 3 then (B (N / c) : ℝ) else if N / 2 < c then 1 else 0) = ZEcho N ξ := by
        have hset : ((Icc 3 N).filter Odd).filter (fun c => c ≤ N / 3) = (Icc 3 (N / 3)).filter Odd := by
          ext c; simp only [mem_filter, mem_Icc]
          exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, by omega⟩, h.2⟩, h.1.2⟩⟩
        rw [hset]; unfold ZEcho
        refine Finset.sum_congr rfl fun c hc => ?_
        simp only [mem_filter, mem_Icc] at hc
        have hc1 : c ≠ 1 := by omega
        simp [hc1, hc.1.2]
      rw [hE]
      set rem := ((Icc 3 N).filter Odd).filter (fun c => ¬ c ≤ N / 3)
      rw [← Finset.sum_filter_add_sum_filter_not rem (fun c => N / 2 < c)]
      have hF : ∑ c ∈ rem.filter (fun c => N / 2 < c),
          sRad (2 * (c : ℝ) * ξ) * (if c = 1 then (B N : ℝ)
            else if c ≤ N / 3 then (B (N / c) : ℝ) else if N / 2 < c then 1 else 0) = ZFast N ξ := by
        have hset : rem.filter (fun c => N / 2 < c) = (Ioc (N / 2) N).filter Odd := by
          ext c; simp only [rem, mem_filter, mem_Icc, mem_Ioc]
          constructor
          · rintro ⟨⟨⟨⟨_, h2⟩, hodd⟩, _⟩, hgt⟩; exact ⟨⟨hgt, h2⟩, hodd⟩
          · rintro ⟨⟨h1, h2⟩, ⟨t, rfl⟩⟩; exact ⟨⟨⟨⟨by omega, h2⟩, ⟨t, rfl⟩⟩, by omega⟩, h1⟩
        rw [hset]; unfold ZFast
        refine Finset.sum_congr rfl fun c hc => ?_
        simp only [mem_filter, mem_Ioc] at hc
        have hc1 : c ≠ 1 := by omega
        have hc3 : ¬ c ≤ N / 3 := by omega
        simp [hc1, hc3, hc.1.1]
      have hZ : ∑ c ∈ rem.filter (fun c => ¬ N / 2 < c),
          sRad (2 * (c : ℝ) * ξ) * (if c = 1 then (B N : ℝ)
            else if c ≤ N / 3 then (B (N / c) : ℝ) else if N / 2 < c then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun c hc => ?_
        simp only [rem, mem_filter, mem_Icc] at hc
        have hc1 : c ≠ 1 := by omega
        simp [hc1, hc.1.2, hc.2]
      rw [hF, hZ]; ring
    exact hcomb.congr_ae hEq_ae.symm
  have hint_rhs : IntervalIntegrable
      (fun ξ => 3 * (((1 / 2 : ℝ) * (B N : ℝ)) ^ 2 + (ZFast N ξ) ^ 2 + (ZEcho N ξ) ^ 2)) volume 0 (1 / 4) :=
    ((intervalIntegrable_const.add hint_fast).add hint_echo).const_mul 3
  have hmono := intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1 / 4)
    hint_delta hint_rhs hdecomp_ae
  rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_const.add hint_fast) hint_echo,
      intervalIntegral.integral_add intervalIntegrable_const hint_fast,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hT1 : ((1 / 4 : ℝ) - 0) * ((1 / 2 : ℝ) * (B N : ℝ)) ^ 2 ≤ C₀ ^ 2 * (N : ℝ) ^ (1 + 2 * ε) := by
    have hBsq : (B N : ℝ) ^ 2 ≤ C₀ ^ 2 * (N : ℝ) ^ (1 + ε) := by
      have h1 : (B N : ℝ) ^ 2 ≤ (C₀ * (N : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) ^ 2 := by
        nlinarith [sq_abs (B N : ℝ), abs_nonneg (B N : ℝ), hbound N hN1]
      have hr : ((N : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) ^ 2 = (N : ℝ) ^ (1 + ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNR_pos)]; congr 1; ring
      calc (B N : ℝ) ^ 2 ≤ (C₀ * (N : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) ^ 2 := h1
        _ = C₀ ^ 2 * ((N : ℝ) ^ ((1 / 2 : ℝ) + ε / 2)) ^ 2 := by ring
        _ = C₀ ^ 2 * (N : ℝ) ^ (1 + ε) := by rw [hr]
    have hpow_le : (N : ℝ) ^ (1 + ε) ≤ (N : ℝ) ^ (1 + 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hNR_ge1 (by linarith)
    nlinarith [sq_nonneg C₀, Real.rpow_nonneg (le_of_lt hNR_pos) (1 + 2 * ε)]
  have hT2 : ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (ZFast N ξ) ^ 2 ≤ (N : ℝ) ^ (1 + 2 * ε) := by
    have h1 : (N : ℝ) ≤ (N : ℝ) ^ (1 + 2 * ε) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hNR_ge1 (show (1 : ℝ) ≤ 1 + 2 * ε by linarith)
    linarith [zfast_energy_bound N]
  have hT3 : ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (ZEcho N ξ) ^ 2 ≤
      C₀ ^ 2 * (1 / ε + 2) * (N : ℝ) ^ (1 + 2 * ε) := by
    set A : ℝ := C₀ * (N : ℝ) ^ (ε / 2)
    have hA : 0 < A := by positivity
    have hind : ∀ y : ℕ, 1 ≤ y → y ≤ N / 3 → |(B y : ℝ)| ≤ A * (y : ℝ) ^ (1 / 2 : ℝ) := by
      intro y hy1 hy2
      have hy_le : (y : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show y ≤ N by omega)
      have hpow : (y : ℝ) ^ ((1 / 2 : ℝ) + ε / 2) = (y : ℝ) ^ (1 / 2 : ℝ) * (y : ℝ) ^ (ε / 2) :=
        Real.rpow_add (Nat.cast_pos.mpr hy1) _ _
      have hyN : (y : ℝ) ^ (ε / 2) ≤ (N : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow (by positivity) hy_le (by linarith)
      calc
        |(B y : ℝ)| ≤ C₀ * (y : ℝ) ^ ((1 / 2 : ℝ) + ε / 2) := hbound y hy1
        _ = C₀ * (y : ℝ) ^ (ε / 2) * (y : ℝ) ^ (1 / 2 : ℝ) := by rw [hpow]; ring
        _ ≤ A * (y : ℝ) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyN (le_of_lt hC₀)) (by positivity)
    have hecho := smith_jordan_echo_bound N A hA hind
    have hlog_le : Real.log (N : ℝ) + 2 ≤ (1 / ε + 2) * (N : ℝ) ^ ε := by
      have h1 : Real.log ((N : ℝ) ^ ε) ≤ (N : ℝ) ^ ε - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hNR_pos] at h1
      have h2 : Real.log (N : ℝ) ≤ (1 / ε) * (N : ℝ) ^ ε := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hε]
        linarith
      have h3 : (1 : ℝ) ≤ (N : ℝ) ^ ε := Real.one_le_rpow hNR_ge1 (le_of_lt hε)
      linarith
    have hAsq : A ^ 2 * (N : ℝ) = C₀ ^ 2 * (N : ℝ) ^ (1 + ε) := by
      dsimp only [A]
      have hr : ((N : ℝ) ^ (ε / 2)) ^ 2 = (N : ℝ) ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNR_pos)]; congr 1; ring
      calc
        (C₀ * (N : ℝ) ^ (ε / 2)) ^ 2 * (N : ℝ)
            = C₀ ^ 2 * (((N : ℝ) ^ (ε / 2)) ^ 2 * (N : ℝ)) := by ring
        _ = C₀ ^ 2 * ((N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ε) := by rw [hr, Real.rpow_one]; ring
        _ = C₀ ^ 2 * (N : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hNR_pos]
    have hcomb_pow : (N : ℝ) ^ (1 + ε) * (N : ℝ) ^ ε = (N : ℝ) ^ (1 + 2 * ε) := by
      rw [← Real.rpow_add hNR_pos]; congr 1; ring
    calc
      ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (ZEcho N ξ) ^ 2
          ≤ A ^ 2 * (N : ℝ) * (Real.log (N : ℝ) + 2) := hecho
      _ ≤ (C₀ ^ 2 * (N : ℝ) ^ (1 + ε)) * ((1 / ε + 2) * (N : ℝ) ^ ε) := by
            rw [hAsq]; exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = C₀ ^ 2 * (1 / ε + 2) * (N : ℝ) ^ (1 + 2 * ε) := by
            rw [← hcomb_pow]; ring
  have hKC : K ≤ C ^ 2 := by
    have hle : Real.sqrt K ≤ C := le_max_right _ _
    have hsq : (Real.sqrt K) ^ 2 ≤ C ^ 2 := by nlinarith [Real.sqrt_nonneg K, hle]
    rwa [Real.sq_sqrt (le_of_lt hK_pos)] at hsq
  have hbound_K : ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (DeltaFlow N ξ) ^ 2 ≤ K * (N : ℝ) ^ (1 + 2 * ε) := by
    have hKeq : 3 * (C₀ ^ 2 * (N : ℝ) ^ (1 + 2 * ε) + (N : ℝ) ^ (1 + 2 * ε) +
        C₀ ^ 2 * (1 / ε + 2) * (N : ℝ) ^ (1 + 2 * ε)) = K * (N : ℝ) ^ (1 + 2 * ε) := by
      dsimp only [K]; ring
    linarith [hmono, hT1, hT2, hT3, hKeq]
  exact le_trans hbound_K (mul_le_mul_of_nonneg_right hKC (by positivity))

private lemma intervalIntegral_mul_sq_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun ξ => (f ξ) ^ 2) volume a b)
    (hg2 : IntervalIntegrable (fun ξ => (g ξ) ^ 2) volume a b)
    (hfg : IntervalIntegrable (fun ξ => f ξ * g ξ) volume a b) :
    (∫ ξ in a..b, f ξ * g ξ) ^ 2 ≤
      (∫ ξ in a..b, (f ξ) ^ 2) * (∫ ξ in a..b, (g ξ) ^ 2) := by
  set Iff : ℝ := ∫ ξ in a..b, (f ξ) ^ 2
  set Ifg : ℝ := ∫ ξ in a..b, f ξ * g ξ
  set Igg : ℝ := ∫ ξ in a..b, (g ξ) ^ 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Iff - 2 * t * Ifg + Igg := by
    intro t
    have hnonneg : 0 ≤ ∫ ξ in a..b, (t * f ξ - g ξ) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
    have hexp : (fun ξ => (t * f ξ - g ξ) ^ 2) =
        fun ξ => t ^ 2 * (f ξ) ^ 2 - (2 * t) * (f ξ * g ξ) + (g ξ) ^ 2 := by
      ext ξ; ring
    rw [hexp,
        intervalIntegral.integral_add ((hf2.const_mul (t ^ 2)).sub (hfg.const_mul (2 * t))) hg2,
        intervalIntegral.integral_sub (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnonneg
    simpa [Iff, Ifg, Igg] using hnonneg
  have hIff_nonneg : 0 ≤ Iff := intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  by_cases h0 : Iff = 0
  · have hIfg0 : Ifg = 0 := by
      by_contra hne
      have hspec := hquad ((Igg + 1) / (2 * Ifg))
      rw [h0, mul_zero, zero_sub] at hspec
      have hcancel : 2 * ((Igg + 1) / (2 * Ifg)) * Ifg = Igg + 1 := by
        field_simp [hne]
      linarith
    rw [h0, hIfg0]
    norm_num
  · have hIff_pos : 0 < Iff := lt_of_le_of_ne hIff_nonneg (Ne.symm h0)
    have hspec := hquad (Ifg / Iff)
    have hmul : 0 ≤ ((Ifg / Iff) ^ 2 * Iff - 2 * (Ifg / Iff) * Ifg + Igg) * Iff :=
      mul_nonneg hspec (le_of_lt hIff_pos)
    have hsimp : ((Ifg / Iff) ^ 2 * Iff - 2 * (Ifg / Iff) * Ifg + Igg) * Iff =
        Iff * Igg - Ifg ^ 2 := by
      field_simp [h0]
      ring
    linarith

private lemma integral_sin_sq_quarter :
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), (Real.sin (2 * π * ξ)) ^ 2 = 1 / 8 := by
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) (1 / 4 : ℝ),
      HasDerivAt (fun t => t / 2 - Real.sin (4 * π * t) / (8 * π))
        ((Real.sin (2 * π * ξ)) ^ 2) ξ := by
    intro ξ _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) ξ := by
      simpa using (hasDerivAt_id ξ).div_const (2 : ℝ)
    have hlin : HasDerivAt (fun t : ℝ => 4 * π * t) (4 * π) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (4 * π)
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (4 * π * t) / (8 * π))
        (Real.cos (4 * π * ξ) * (4 * π) / (8 * π)) ξ :=
      ((Real.hasDerivAt_sin (4 * π * ξ)).comp ξ hlin).div_const (8 * π)
    have hsub := h1.sub h2
    have htrig : (1 / 2 : ℝ) - Real.cos (4 * π * ξ) * (4 * π) / (8 * π) =
        (Real.sin (2 * π * ξ)) ^ 2 := by
      have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
      have hcos4 : Real.cos (4 * π * ξ) = 1 - 2 * (Real.sin (2 * π * ξ)) ^ 2 := by
        have harg : 4 * π * ξ = 2 * (2 * π * ξ) := by ring
        rw [harg, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (2 * π * ξ)]
      rw [hcos4]
      field_simp [hpi]
      ring
    rw [← htrig]
    exact hsub
  have hcont : Continuous (fun ξ : ℝ => (Real.sin (2 * π * ξ)) ^ 2) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (1 / 4))]
  have hpi4 : 4 * π * (1 / 4 : ℝ) = π := by ring
  rw [hpi4, Real.sin_pi]
  norm_num

private lemma intervalIntegrable_step_mul {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) :
    IntervalIntegrable (fun ξ => if a ≤ ξ then φ ξ else 0) volume 0 (1 / 4) := by
  let g : ℝ → ℝ := fun ξ => if a ≤ ξ then φ ξ else 0
  have h1_ae : g =ᵐ[volume.restrict (Set.uIoc 0 a)] (fun _ => (0 : ℝ)) := by
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ a} = 0)] with x hx hmem
    rw [Set.uIoc_of_le ha0] at hmem
    simp [g, not_le.mpr (lt_of_le_of_ne hmem.2 hx)]
  have h2_ae : g =ᵐ[volume.restrict (Set.uIoc a (1 / 4))] φ := by
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun x hmem => ?_
    rw [Set.uIoc_of_le ha1] at hmem
    simp [g, le_of_lt hmem.1]
  exact ((intervalIntegrable_const (c := (0 : ℝ))).congr_ae h1_ae.symm).trans
    ((hφ.intervalIntegrable a (1 / 4)).congr_ae h2_ae.symm)

private lemma intervalIntegrable_deltaFlow_data (N : ℕ) (hN : 2 ≤ N) :
    IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * DeltaFlow N ξ) volume 0 (1 / 4) ∧
    IntervalIntegrable (fun ξ => (DeltaFlow N ξ) ^ 2) volume 0 (1 / 4) := by
  let S : Finset ℕ := (Ioc (N / 2) N).filter Odd
  let idx := S.sigma (fun m => (Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m))
  let pt (p : Σ _m : ℕ, ℕ) : ℝ := (p.2 : ℝ) / (2 * (p.1 : ℝ))
  have hpt_bounds : ∀ p ∈ idx, 0 ≤ pt p ∧ pt p ≤ 1 / 4 := by
    intro p hp
    simp only [idx, S, mem_sigma, mem_filter, mem_Ioc, mem_Icc] at hp
    have hm3 : 3 ≤ p.1 := by rcases hp.1.2 with ⟨t, ht⟩; omega
    have h4j : p.2 * 4 ≤ 1 * (2 * p.1) := by omega
    refine ⟨by dsimp only [pt]; positivity, ?_⟩
    dsimp only [pt]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast h4j
  have hdelta_eq : ∀ ξ ∈ Set.uIoc (0 : ℝ) (1 / 4 : ℝ),
      DeltaFlow N ξ = ∑ p ∈ idx, (-1 : ℝ) ^ p.2 * (if pt p ≤ ξ then (1 : ℝ) else 0) := by
    intro ξ hξ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)] at hξ
    unfold DeltaFlow
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [S, mem_filter, mem_Ioc] at hm
    have hm3 : 3 ≤ m := by rcases hm.2 with ⟨t, rfl⟩; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hξ0 : 0 ≤ ξ := le_of_lt hξ.1
    have hfl_le : Nat.floor (2 * (m : ℝ) * ξ) ≤ (m - 1) / 2 := by
      rcases hm.2 with ⟨t, rfl⟩
      have hlt : 2 * ((2 * t + 1 : ℕ) : ℝ) * ξ < ((t + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith [hξ.2, Nat.cast_nonneg (α := ℝ) t]
      have hfl : Nat.floor (2 * ((2 * t + 1 : ℕ) : ℝ) * ξ) < t + 1 :=
        (Nat.floor_lt (by positivity)).mpr hlt
      omega
    have hfilt :
        (Icc 1 (Nat.floor (2 * (m : ℝ) * ξ))).filter (fun j => Nat.Coprime j m) =
        ((Icc 1 ((m - 1) / 2)).filter (fun j => Nat.Coprime j m)).filter
          (fun (j : ℕ) => (j : ℝ) / (2 * (m : ℝ)) ≤ ξ) := by
      ext j
      simp only [mem_filter, mem_Icc]
      have hiff : j ≤ Nat.floor (2 * (m : ℝ) * ξ) ↔ (j : ℝ) / (2 * (m : ℝ)) ≤ ξ := by
        rw [Nat.le_floor_iff (by positivity), div_le_iff₀ (by positivity), mul_comm ξ]
      rw [hiff]
      constructor
      · rintro ⟨⟨h1, h2⟩, hcop⟩
        exact ⟨⟨⟨h1, le_trans (hiff.mpr h2) hfl_le⟩, hcop⟩, h2⟩
      · rintro ⟨⟨⟨h1, _⟩, hcop⟩, h2⟩
        exact ⟨⟨h1, h2⟩, hcop⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [pt]
    split_ifs <;> ring
  constructor
  · have hsum_int : IntervalIntegrable
        (fun ξ => ∑ p ∈ idx, (-1 : ℝ) ^ p.2 * (if pt p ≤ ξ then Real.sin (2 * π * ξ) else 0))
        volume 0 (1 / 4) := by
      refine intervalIntegrable_finset_sum' idx _ fun p hp => ?_
      exact (intervalIntegrable_step_mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        (hpt_bounds p hp).1 (hpt_bounds p hp).2).const_mul _
    refine hsum_int.congr_ae ?_
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    dsimp only
    rw [hdelta_eq ξ hξ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> ring
  · have hsum_sq_int : IntervalIntegrable
        (fun ξ => ∑ p ∈ idx, ∑ q ∈ idx,
          ((-1 : ℝ) ^ p.2 * (-1 : ℝ) ^ q.2) * (if max (pt p) (pt q) ≤ ξ then (1 : ℝ) else 0))
        volume 0 (1 / 4) := by
      refine intervalIntegrable_finset_sum' idx _ fun p hp =>
        intervalIntegrable_finset_sum' idx _ fun q hq => ?_
      have hmax0 : 0 ≤ max (pt p) (pt q) := le_trans (hpt_bounds p hp).1 (le_max_left _ _)
      have hmax1 : max (pt p) (pt q) ≤ 1 / 4 := max_le (hpt_bounds p hp).2 (hpt_bounds q hq).2
      exact (intervalIntegrable_step_mul continuous_const hmax0 hmax1).const_mul _
    refine hsum_sq_int.congr_ae ?_
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun ξ hξ => ?_
    dsimp only
    rw [hdelta_eq ξ hξ, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hp : pt p ≤ ξ <;> by_cases hq : pt q ≤ ξ <;> simp [max_le_iff, hp, hq]

/-- Cota puntual de Cauchy-Schwarz sobre `quadrant_integral_exact`: |B(N)| ≤ π√2 · √(QuadrantEnergy N). -/
theorem mertens_le_sqrt_quadrant_energy (N : ℕ) (hN : 2 ≤ N) :
    |(B N : ℝ)| ≤ π * Real.sqrt 2 * Real.sqrt (QuadrantEnergy N) := by
  have hdata := intervalIntegrable_deltaFlow_data N hN
  have hsin2 : IntervalIntegrable (fun ξ => (Real.sin (2 * π * ξ)) ^ 2) volume 0 (1 / 4) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 (1 / 4)
  have hcs := intervalIntegral_mul_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 4) hsin2 hdata.2 hdata.1
  rw [integral_sin_sq_quarter] at hcs
  have hBsq : (B N : ℝ) ^ 2 ≤ 2 * π ^ 2 * QuadrantEnergy N := by
    rw [quadrant_integral_exact N hN, mul_pow]
    unfold QuadrantEnergy
    nlinarith [Real.pi_pos]
  have hQ_nonneg : 0 ≤ QuadrantEnergy N :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun _ _ => sq_nonneg _)
  have hrhs_sq : (π * Real.sqrt 2 * Real.sqrt (QuadrantEnergy N)) ^ 2 =
      2 * π ^ 2 * QuadrantEnergy N := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hQ_nonneg]
    ring
  rw [← hrhs_sq] at hBsq
  have habs := sq_le_sq.mp hBsq
  have hrhs_nonneg : 0 ≤ π * Real.sqrt 2 * Real.sqrt (QuadrantEnergy N) :=
    mul_nonneg (mul_nonneg (le_of_lt Real.pi_pos) (Real.sqrt_nonneg 2)) (Real.sqrt_nonneg _)
  rwa [abs_of_nonneg hrhs_nonneg] at habs

/-- Dirección recíproca: `HypothesisQuadrantEnergy → HypothesisMertens`. -/
theorem quadrant_energy_implies_mertens (hQ : HypothesisQuadrantEnergy) :
    HypothesisMertens := by
  refine ⟨fun ε hε => ?_⟩
  obtain ⟨C, hC, hbound⟩ := hQ.bound ε hε
  set C' : ℝ := max 1 (π * Real.sqrt 2 * C)
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C', hC'_pos, fun N hN => ?_⟩
  by_cases h1 : N = 1
  · subst h1
    have hB1 : B 1 = 1 := B_one
    have hle1 : (1 : ℝ) ≤ C' := le_max_left _ _
    simpa [hB1] using hle1
  · have hN2 : 2 ≤ N := by omega
    have hE := hbound N hN2
    have hsqrt_le : Real.sqrt (QuadrantEnergy N) ≤ C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by
      have hr : (C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε)) ^ 2 = C ^ 2 * (N : ℝ) ^ (1 + 2 * ε) := by
        rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 / 2 : ℝ) + ε)), ← Real.rpow_mul (Nat.cast_nonneg N)]
        congr 2; ring
      rw [← hr] at hE
      have hsq := Real.sqrt_le_sqrt hE
      rwa [Real.sqrt_sq (by positivity)] at hsq
    calc
      |(B N : ℝ)| ≤ π * Real.sqrt 2 * Real.sqrt (QuadrantEnergy N) :=
        mertens_le_sqrt_quadrant_energy N hN2
      _ ≤ π * Real.sqrt 2 * (C * (N : ℝ) ^ ((1 / 2 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = (π * Real.sqrt 2 * C) * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) := by ring
      _ ≤ C' * (N : ℝ) ^ ((1 / 2 : ℝ) + ε) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- TEOREMA DE EQUIVALENCIA EXACTA EN EL PRIMER CUADRANTE (tipo Franel-Landau). -/
theorem mertens_iff_quadrant_energy :
    HypothesisMertens ↔ HypothesisQuadrantEnergy := by
  constructor
  · intro hM
    refine ⟨fun ε hε => ?_⟩
    obtain ⟨C, hC, h⟩ := critical_mertens_and_franel_closure hM ε hε
    exact ⟨C, hC, fun N hN => (h N hN).2⟩
  · exact quadrant_energy_implies_mertens



/-- Integral de `sin(2πξ) * sRad(2cξ)` en una celda [a, b] donde ⌊2cξ⌋ = r es constante. -/
private lemma integral_sin_mul_sRad_cell (c r : ℕ) (hc : 0 < c) (a b : ℝ) (hab : a ≤ b)
    (ha : (r : ℝ) ≤ 2 * (c : ℝ) * a) (hb : 2 * (c : ℝ) * b ≤ (r : ℝ) + 1) :
    IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ)) volume a b ∧
    ∫ ξ in a..b, Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ) =
      ((1 / 2 : ℝ) * (-1 : ℝ) ^ r) *
        ((Real.cos (2 * π * a) - Real.cos (2 * π * b)) / (2 * π)) := by
  let f : ℝ → ℝ := fun ξ => Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ)
  let g : ℝ → ℝ := fun ξ => ((1 / 2 : ℝ) * (-1 : ℝ) ^ r) * Real.sin (2 * π * ξ)
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hae : f =ᵐ[volume.restrict (Set.uIoc a b)] g := by
    change ∀ᵐ _ ∂_, _
    rw [MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {x : ℝ | ¬ x ≠ b} = 0)] with ξ hne hmem
    rw [Set.uIoc_of_le hab] at hmem
    have hlt : ξ < b := lt_of_le_of_ne hmem.2 hne
    have hlo : (r : ℝ) ≤ 2 * (c : ℝ) * ξ := by nlinarith [hmem.1]
    have hhi : 2 * (c : ℝ) * ξ < (r : ℝ) + 1 := by nlinarith [hlt]
    have hfl : Int.floor (2 * (c : ℝ) * ξ) = (r : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by simpa using hlo, by simpa using hhi⟩
    dsimp only [f, g]
    unfold sRad
    rw [hfl, zpow_natCast]
    ring
  have hcont_sin : Continuous (fun ξ : ℝ => Real.sin (2 * π * ξ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hint_g : IntervalIntegrable g volume a b :=
    (hcont_sin.intervalIntegrable a b).const_mul _
  refine ⟨hint_g.congr_ae hae.symm, ?_⟩
  rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_restrict_iff' measurableSet_uIoc |>.mp hae)]
  dsimp only [g]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hderiv : ∀ ξ ∈ Set.uIcc a b,
      HasDerivAt (fun t => -Real.cos (2 * π * t) / (2 * π)) (Real.sin (2 * π * ξ)) ξ := by
    intro ξ _
    have hlin : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 * π)
    have hcos := (Real.hasDerivAt_cos (2 * π * ξ)).comp ξ hlin
    have hneg := hcos.neg.div_const (2 * π)
    have hsimp : -(-Real.sin (2 * π * ξ) * (2 * π)) / (2 * π) = Real.sin (2 * π * ξ) := by
      have hpi : (2 * π : ℝ) ≠ 0 := by positivity
      field_simp [hpi]
    simpa [hsimp] using hneg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_sin.intervalIntegrable a b)]
  ring

/-- Evaluación exacta de ∫₀^{1/4} sin(2πξ) sRad(2(2k+1)ξ) dξ particionando en k+1 celdas. -/
private lemma integral_sin_mul_sRad_quarter (k : ℕ) :
    IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * sRad (2 * ((2 * k + 1 : ℕ) : ℝ) * ξ))
      volume 0 (1 / 4) ∧
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * ξ) * sRad (2 * ((2 * k + 1 : ℕ) : ℝ) * ξ) =
      (1 / (4 * π)) *
        (∑ r ∈ range k, (-1 : ℝ) ^ r *
            (Real.cos ((r : ℝ) * (π / ((2 * k + 1 : ℕ) : ℝ))) -
             Real.cos (((r + 1 : ℕ) : ℝ) * (π / ((2 * k + 1 : ℕ) : ℝ)))) +
          (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * (π / ((2 * k + 1 : ℕ) : ℝ)))) := by
  let c : ℕ := 2 * k + 1
  have hc_pos : 0 < c := by dsimp only [c]; omega
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)
  let pt : ℕ → ℝ := fun r => (r : ℝ) / (2 * (c : ℝ))
  have hmul_pt : ∀ r : ℕ, 2 * (c : ℝ) * pt r = (r : ℝ) := by
    intro r; dsimp only [pt]; field_simp [hc0]
  have harg_pt : ∀ r : ℕ, 2 * π * pt r = (r : ℝ) * (π / (c : ℝ)) := by
    intro r; dsimp only [pt]; field_simp [hc0]
  have hcell : ∀ r < k,
      IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ))
        volume (pt r) (pt (r + 1)) ∧
      ∫ ξ in pt r..pt (r + 1), Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ) =
        (1 / (4 * π)) * ((-1 : ℝ) ^ r *
          (Real.cos ((r : ℝ) * (π / (c : ℝ))) - Real.cos (((r + 1 : ℕ) : ℝ) * (π / (c : ℝ))))) := by
    intro r _
    have hle : pt r ≤ pt (r + 1) := by
      dsimp only [pt]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ r) (by positivity)
    have hbase := integral_sin_mul_sRad_cell c r hc_pos (pt r) (pt (r + 1)) hle
      (le_of_eq (hmul_pt r).symm) (by rw [hmul_pt (r + 1)]; push_cast; linarith)
    refine ⟨hbase.1, ?_⟩
    rw [hbase.2, harg_pt r, harg_pt (r + 1)]
    ring
  have hint_prefix : ∀ n ≤ k,
      IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ))
        volume (pt 0) (pt n) := by
    intro n hn
    induction n with
    | zero => exact IntervalIntegrable.refl
    | succ n ih => exact (ih (by omega)).trans (hcell n (by omega)).1
  have hlast_le : pt k ≤ 1 / 4 := by
    dsimp only [pt, c]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h4 : k * 4 ≤ 1 * (2 * (2 * k + 1)) := by omega
    exact_mod_cast h4
  have hlast_ub : 2 * (c : ℝ) * (1 / 4 : ℝ) ≤ (k : ℝ) + 1 := by
    dsimp only [c]; push_cast; linarith
  have hlast := integral_sin_mul_sRad_cell c k hc_pos (pt k) (1 / 4) hlast_le
    (le_of_eq (hmul_pt k).symm) hlast_ub
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hint0k : IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ))
      volume 0 (pt k) := by
    simpa [hpt0] using hint_prefix k le_rfl
  refine ⟨hint0k.trans hlast.1, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals hint0k hlast.1]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := pt) (n := k)
    (fun r hr => (hcell r hr).1)
  rw [hpt0] at hsum
  rw [← hsum]
  have hsum_val :
      ∑ r ∈ range k, ∫ ξ in pt r..pt (r + 1), Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ) =
      (1 / (4 * π)) * ∑ r ∈ range k, (-1 : ℝ) ^ r *
        (Real.cos ((r : ℝ) * (π / (c : ℝ))) - Real.cos (((r + 1 : ℕ) : ℝ) * (π / (c : ℝ)))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r hr => (hcell r (mem_range.mp hr)).2
  rw [hsum_val, hlast.2, harg_pt k]
  have hpi2 : 2 * π * (1 / 4 : ℝ) = π / 2 := by ring
  rw [hpi2, Real.cos_pi_div_two]
  ring

/-- Identidad telescópica trigonométrica exacta para el coseno alternado. -/
private lemma trig_alt_sum_mul_cos (α : ℝ) (k : ℕ) :
    (∑ r ∈ range k, (-1 : ℝ) ^ r * (Real.cos ((r : ℝ) * α) - Real.cos (((r + 1 : ℕ) : ℝ) * α)) +
      (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * α)) * Real.cos (α / 2) =
    (-1 : ℝ) ^ k * Real.cos (((k : ℝ) + 1 / 2) * α) := by
  induction k with
  | zero =>
    simp [div_eq_mul_inv, mul_comm]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ r ∈ range k, (-1 : ℝ) ^ r * (Real.cos ((r : ℝ) * α) - Real.cos (((r + 1 : ℕ) : ℝ) * α)) +
          (-1 : ℝ) ^ k * (Real.cos ((k : ℝ) * α) - Real.cos (((k + 1 : ℕ) : ℝ) * α)) +
          (-1 : ℝ) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * α)) * Real.cos (α / 2) =
        (∑ r ∈ range k, (-1 : ℝ) ^ r * (Real.cos ((r : ℝ) * α) - Real.cos (((r + 1 : ℕ) : ℝ) * α)) +
          (-1 : ℝ) ^ k * Real.cos ((k : ℝ) * α)) * Real.cos (α / 2) +
        (-1 : ℝ) ^ (k + 1) * (2 * Real.cos (((k + 1 : ℕ) : ℝ) * α) * Real.cos (α / 2)) := by
      rw [pow_succ]
      ring
    have hprod :
        2 * Real.cos (((k + 1 : ℕ) : ℝ) * α) * Real.cos (α / 2) =
        Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * α) + Real.cos (((k : ℝ) + 1 / 2) * α) := by
      have h1 : (((k + 1 : ℕ) : ℝ) + 1 / 2) * α = ((k + 1 : ℕ) : ℝ) * α + α / 2 := by ring
      have h2 : ((k : ℝ) + 1 / 2) * α = ((k + 1 : ℕ) : ℝ) * α - α / 2 := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]
      ring
    rw [hsplit, ih, hprod, pow_succ]
    ring

/-- Teorema de Ortogonalidad de Ecos (Preprint VII):
    Toda onda de Rademacher impar con c ≥ 3 es exactamente ortogonal a sin(2πξ) en [0, 1/4]. -/
theorem rademacher_orthog_sin (c : ℕ) (hc3 : 3 ≤ c) (hodd : Odd c) :
    ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ) = 0 := by
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  rw [(integral_sin_mul_sRad_quarter k).2]
  set α : ℝ := π / ((2 * k + 1 : ℕ) : ℝ)
  have htel := trig_alt_sum_mul_cos α k
  have harg : ((k : ℝ) + 1 / 2) * α = π / 2 := by
    dsimp only [α]
    have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at hne ⊢
    field_simp [hne]
  rw [harg, Real.cos_pi_div_two, mul_zero] at htel
  have hcos_pos : 0 < Real.cos (α / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨?_, ?_⟩
    · have hpos : 0 < α / 2 := by dsimp only [α]; positivity
      linarith [Real.pi_pos]
    · dsimp only [α]
      have hgt : (2 : ℝ) < 2 * ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 < 2 * (2 * k + 1) by omega)
      have hdiv : π / ((2 * k + 1 : ℕ) : ℝ) / 2 = π / (2 * ((2 * k + 1 : ℕ) : ℝ)) := by ring
      rw [hdiv]
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) hgt
  have hsum_zero := (mul_eq_zero.mp htel).resolve_right (ne_of_gt hcos_pos)
  rw [hsum_zero, mul_zero]

/-- Teorema de Obstrucción Ortogonal (forma cuadrática):
    La distancia cuadrática en L²([0, 1/4]) entre el Nivel Cero s(2ξ) y cualquier
    combinación lineal finita de ecos impares c ≥ 3 es al menos 1 / (2π²). -/
theorem level_zero_orthogonal_obstruction (S : Finset ℕ)
    (hS : ∀ c ∈ S, 3 ≤ c ∧ Odd c) (w : ℕ → ℝ) :
    1 / (2 * π ^ 2) ≤
      ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ),
        (sRad (2 * ξ) - ∑ c ∈ S, w c * sRad (2 * (c : ℝ) * ξ)) ^ 2 := by
  let g : ℝ → ℝ := fun ξ => sRad (2 * ξ) - ∑ c ∈ S, w c * sRad (2 * (c : ℝ) * ξ)
  have hsin2 : IntervalIntegrable (fun ξ => (Real.sin (2 * π * ξ)) ^ 2) volume 0 (1 / 4) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).intervalIntegrable 0 (1 / 4)
  have h1_data :
      IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * sRad (2 * ξ)) volume 0 (1 / 4) ∧
      ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * ξ) * sRad (2 * ξ) = 1 / (4 * π) := by
    have h0 := integral_sin_mul_sRad_quarter 0
    simpa using h0
  have hint_echo_term : ∀ c ∈ S,
      IntervalIntegrable (fun ξ => w c * (Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ)))
        volume 0 (1 / 4) := by
    intro c hc
    rcases (hS c hc).2 with ⟨k, rfl⟩
    exact (integral_sin_mul_sRad_quarter k).1.const_mul (w (2 * k + 1))
  have hfg_eq : (fun ξ => Real.sin (2 * π * ξ) * g ξ) =
      fun ξ => Real.sin (2 * π * ξ) * sRad (2 * ξ) -
        ∑ c ∈ S, w c * (Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ)) := by
    ext ξ; dsimp only [g]; rw [mul_sub, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun c _ => by ring
  have hfg : IntervalIntegrable (fun ξ => Real.sin (2 * π * ξ) * g ξ) volume 0 (1 / 4) := by
    rw [hfg_eq]
    exact h1_data.1.sub (intervalIntegrable_finset_sum' S _ hint_echo_term)
  have hg2 : IntervalIntegrable (fun ξ => (g ξ) ^ 2) volume 0 (1 / 4) := by
    let S' : Finset ℕ := insert 1 S
    let w' : ℕ → ℝ := fun c => if c = 1 then 1 else -w c
    have hS' : ∀ c ∈ S', 0 < c := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hcS
      · exact zero_lt_one
      · exact lt_of_lt_of_le (by norm_num) (hS c hcS).1
    have h1not : 1 ∉ S := fun h1 => by linarith [(hS 1 h1).1]
    have hg_eq : (fun ξ => (g ξ) ^ 2) = fun ξ => (∑ c ∈ S', sRad (2 * (c : ℝ) * ξ) * w' c) ^ 2 := by
      ext ξ
      congr 1
      dsimp only [g, S', w']
      rw [Finset.sum_insert h1not]
      have hrest :
          ∑ c ∈ S, sRad (2 * (c : ℝ) * ξ) * (if c = 1 then (1 : ℝ) else -w c) =
          -(∑ c ∈ S, w c * sRad (2 * (c : ℝ) * ξ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc1 : c ≠ 1 := by linarith [(hS c hc).1]
        simp [hc1]
        ring
      rw [hrest]
      simp [sub_eq_add_neg]
    rw [hg_eq]
    exact intervalIntegrable_sum_sRad_sq S' hS' w'
  have hcs := intervalIntegral_mul_sq_le (by norm_num : (0 : ℝ) ≤ 1 / 4) hsin2 hg2 hfg
  rw [integral_sin_sq_quarter] at hcs
  have hval : ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (2 * π * ξ) * g ξ = 1 / (4 * π) := by
    rw [hfg_eq, intervalIntegral.integral_sub h1_data.1 (intervalIntegrable_finset_sum' S _ hint_echo_term),
        h1_data.2, integral_finset_sum' S _ hint_echo_term]
    have hzero :
        ∑ c ∈ S, ∫ ξ in (0 : ℝ)..(1 / 4 : ℝ),
          w c * (Real.sin (2 * π * ξ) * sRad (2 * (c : ℝ) * ξ)) = 0 := by
      refine Finset.sum_eq_zero fun c hc => ?_
      rw [intervalIntegral.integral_const_mul,
          rademacher_orthog_sin c (hS c hc).1 (hS c hc).2, mul_zero]
    rw [hzero, sub_zero]
  rw [hval] at hcs
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hsq : (1 / (4 * π)) ^ 2 = (1 / 8 : ℝ) * (1 / (2 * π ^ 2)) := by
    field_simp [hpi]
    ring
  linarith

/-- Corolario en norma L²([0, 1/4]): dist(s(2·), span{s(2c·) : c ≥ 3 impar}) ≥ √2 / (2π). -/
theorem level_zero_orthogonal_obstruction_sqrt (S : Finset ℕ)
    (hS : ∀ c ∈ S, 3 ≤ c ∧ Odd c) (w : ℕ → ℝ) :
    Real.sqrt 2 / (2 * π) ≤
      Real.sqrt (∫ ξ in (0 : ℝ)..(1 / 4 : ℝ),
        (sRad (2 * ξ) - ∑ c ∈ S, w c * sRad (2 * (c : ℝ) * ξ)) ^ 2) := by
  have h := level_zero_orthogonal_obstruction S hS w
  have hsq : (Real.sqrt 2 / (2 * π)) ^ 2 = 1 / (2 * π ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring
  rw [← hsq] at h
  have hsqrt := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

end FareySmithJordan
