import Q484.Local.WeightedLetterIdentity
import Q484.HeightFull.ChosenPsiFamilyIdeal
import Q484.HeightFull.ChosenPsiOrder
import Q484.HeightFull.ChosenIdealClear
namespace Q484.Signed.Direct
open Q484.Local Q484.Readout Q484.Smooth Q484.HeightGrid NumberField MvPolynomial
open scoped Classical NumberField
variable {V F : Type} [Field F] [NumberField F] {d : ℕ}
    {Q D L : Ideal (𝓞 F)}

private theorem psiRawConv {a b : (Fin d → ℕ) → F} {k : Fin d → ℕ}
    (ha : ∀ j ≤ k, IdealClears Q (a j)) (hb : ∀ j ≤ k, IdealClears D (b j)) :
    IdealClears (Q*D) (jetConvolution a b k) := by
  unfold jetConvolution
  refine IdealClears.sum fun ij hij => ?_
  have he : ij.1 + ij.2 = k := by simpa using hij
  exact (ha _ (le_self_add.trans_eq he)).mul (hb _ (le_add_self.trans_eq he))

private theorem psiRawOne (k : Fin d → ℕ) :
    IdealClears D (if k = 0 then (1:F) else 0) := by
  split
  · exact fun a _ => ⟨a,mul_one _⟩
  · exact fun a _ => ⟨0,by simp⟩

theorem psiRawClear (p : MvPolynomial V F) (raw : V → (Fin d → ℕ) → F)
    {E J : ℕ} (hd : p.totalDegree ≤ E) (hp : gridIdealClear Q p)
    (ha : ∀ i k, (∑ j, k j) ≤ J → IdealClears D (raw i k))
    (k : Fin d → ℕ) (hk : (∑ j, k j) ≤ J) :
    IdealClears (Q*D^E) (letterCoeff p raw k) := by
  have pow (i : V) (n : ℕ) : ∀ l ≤ k, IdealClears (D^n) (letterPower (raw i) n l) := by
    induction n with
    | zero => exact fun l _ => psiRawOne l
    | succ n ih =>
      intro l hl
      rw [letterPower,pow_succ]
      exact psiRawConv (fun j hj => ih j (hj.trans hl)) (fun j hj =>
        ha i j ((Finset.sum_le_sum fun r _ => (hj.trans hl) r).trans hk))
  have prod (m : V →₀ ℕ) (s : List V) :
      ∀ l ≤ k, IdealClears (D^(s.map fun i => m i).sum) (letterProduct raw m s l) := by
    induction s with
    | nil => exact fun l _ => psiRawOne l
    | cons i s ih =>
      intro l hl
      rw [List.map_cons,List.sum_cons,pow_add,letterProduct]
      exact psiRawConv (fun j hj => pow i _ j (hj.trans hl)) (fun j hj => ih j (hj.trans hl))
  unfold letterCoeff
  refine IdealClears.sum fun m hm => (hp m).mul ?_
  have h := prod m m.support.toList k le_rfl
  have he : (m.support.toList.map fun i => m i).sum = ∑ i ∈ m.support, m i := by simp
  rw [he] at h
  exact h.restrict (Ideal.pow_le_pow_right ((le_totalDegree hm).trans hd))

theorem psiRawOrd (v : FinitePlace F) (Q D L : Ideal (𝓞 F)) (E : ℕ)
    (h : emultiplicity v.maximalIdeal.asIdeal D ≤ emultiplicity v.maximalIdeal.asIdeal L)
    (n : ℕ) (hn : Q*D^E ≤ v.maximalIdeal.asIdeal ^ n) :
    Q*L^E ≤ v.maximalIdeal.asIdeal ^ n := by
  simpa using chosenPsiOrder v Q 1 D 1 L 1 E 0 0 0 h le_rfl n (by simpa using hn)

theorem psiRawOrdOfLe (v : FinitePlace F) (Q D L : Ideal (𝓞 F)) (E : ℕ)
    (h : ∀ j : ℕ, D ≤ v.maximalIdeal.asIdeal ^ j → L ≤ v.maximalIdeal.asIdeal ^ j) :
    ∀ n : ℕ, Q*D^E ≤ v.maximalIdeal.asIdeal ^ n → Q*L^E ≤ v.maximalIdeal.asIdeal ^ n := by
  apply psiRawOrd v Q D L E
  have hl (j : ℕ) (hj : (j : ℕ∞) ≤ emultiplicity v.maximalIdeal.asIdeal D) :
      (j : ℕ∞) ≤ emultiplicity v.maximalIdeal.asIdeal L :=
    pow_dvd_iff_le_emultiplicity.mp (Ideal.dvd_iff_le.mpr
      (h j (Ideal.dvd_iff_le.mp (pow_dvd_iff_le_emultiplicity.mpr hj))))
  generalize emultiplicity v.maximalIdeal.asIdeal L = b at *
  induction b using ENat.recTopCoe with
  | top => exact le_top
  | coe b =>
    by_contra! ht
    have he := hl (b+1) (by rw [Nat.cast_add,Nat.cast_one]; exact Order.add_one_le_of_lt ht)
    exact (show ¬ b+1 ≤ b by omega) (by exact_mod_cast he)

theorem psiRawDyadic {S I : Type} (ρ : F →+* ℂ) (ii : F) (hi : ρ ii = Complex.I)
    (bits E J : ℕ) (p : S → MvPolynomial V F) (raw : I → V → (Fin d → ℕ) → F)
    (den : I → Ideal (𝓞 F)) (hd : ∀ u, (p u).totalDegree ≤ E)
    (hp : ∀ u e, ∃ a c : ℤ, (2:F)^bits * (p u).coeff e = (a:F) + (c:F)*ii)
    (ha : ∀ y i k, (∑ j, k j) ≤ J → IdealClears (den y) (raw y i k)) :
    ∀ u y k, (∑ j, k j) ≤ J →
      IdealClears (Ideal.span {((2:𝓞 F)^bits)} * den y ^ E) (letterCoeff (p u) (raw y) k) :=
  fun u y k hk => psiRawClear (p u) (raw y) (hd u)
    (psiFamily_dyadic_clear ρ ii hi bits p hp u) (ha y) k hk

theorem psiRawPrice (Q D : Ideal (𝓞 F)) (E : ℕ) (hq : Q ≠ ⊥) (hd : D ≠ ⊥) :
    Q*D^E ≠ ⊥ ∧ normalizedLogNorm (Q*D^E) =
      normalizedLogNorm Q + (E:ℝ)*normalizedLogNorm D := by
  refine ⟨mul_ne_zero hq (pow_ne_zero E hd),?_⟩
  have h₁ : (Ideal.absNorm Q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hq)
  have h₂ : (Ideal.absNorm D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hd)
  unfold normalizedLogNorm
  rw [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,Real.log_mul h₁ (pow_ne_zero E h₂),
    Real.log_pow,add_div,mul_div_assoc]

theorem psiRawDyadicPrice (bits E : ℕ) (D : Ideal (𝓞 F)) (hd : D ≠ ⊥) :
    let Q := Ideal.span {((2:𝓞 F)^bits)}
    Q*D^E ≠ ⊥ ∧ normalizedLogNorm (Q*D^E) =
      bits*Real.log 2 + (E:ℝ)*normalizedLogNorm D := by
  intro Q
  have hn : 0 < (2:ℕ)^bits := by positivity
  have he : Q = Ideal.span {(↑((2:ℕ)^bits) : 𝓞 F)} := by simp [Q]
  have hq : Q ≠ ⊥ := by rw [he]; exact natCast_span_ne_bot hn
  obtain ⟨hne,hcost⟩ := psiRawPrice Q D E hq hd
  refine ⟨hne,?_⟩
  rw [hcost,he,normalizedLogNorm_natCast,Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]

#print axioms psiRawPrice
#print axioms psiRawDyadicPrice
#print axioms psiRawDyadic
#print axioms psiRawOrdOfLe
#print axioms psiRawClear
#print axioms psiRawOrd
end Q484.Signed.Direct


