import Q484.SignedFull.ScaledChoice
import Q484.Mixed.ComplexTorus

namespace Q484.Height
open Matrix Q484.Crystal Q484.Readout Q484.Main Q484.Stopping Q484.Scales Filter
noncomputable section
variable {I J : Type}

def twistTau : ℂ := 2 * Real.pi * Complex.I

theorem twist_complex_lift {F : Type} [Field F] (σ : F →+* ℂ) (ω : J → Fˣ)
    {h : ℕ} (hh : 0 < h) (ht : ∀ j, ω j ^ h = 1) (γ H : J → ℂ) :
    ∃ a : J → ℤ, ∀ j, Complex.log (σ (ω j : F)) = a j * twistTau / h ∧
      Complex.exp (γ j - a j * twistTau / h) * H j =
        Complex.exp (γ j) * H j / σ (ω j : F) := by
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have he (j : J) : Complex.exp ((h : ℂ) * Complex.log (σ (ω j : F))) = 1 := by
    rw [Complex.exp_nat_mul, Complex.exp_log ((map_ne_zero σ).mpr (ω j).ne_zero),
      ← map_pow, ← Units.val_pow_eq_pow_val, ht, Units.val_one, map_one]
  choose a ha using fun j => Complex.exp_eq_one_iff.mp (he j)
  refine ⟨a, fun j => ?_⟩
  have eq : Complex.log (σ (ω j : F)) = a j * twistTau / h :=
    (eq_div_iff hn).mpr ((mul_comm _ _).trans (ha j))
  refine ⟨eq,?_⟩
  rw [← eq, Complex.exp_sub, Complex.exp_log ((map_ne_zero σ).mpr (ω j).ne_zero),div_mul_eq_mul_div]

def twistV (Ω : Matrix (Fin 2) (Fin 2) ℂ) (b : I → Fin 2 → ℂ) (i : I) : Fin 2 → ℂ :=
  -(Ω.adjugate *ᵥ b i)

def twistCross (row : J → I) (χ q : J → ℂ) (v : I → Fin 2 → ℂ) (j : J) :=
  χ j * v (row j) 0 - q j * v (row j) 1

/-- The four block equations Cw = τe. Both pure blocks are retained. -/
def twistComparison (Ω : Matrix (Fin 2) (Fin 2) ℂ) (row : J → I)
    (b : I → Fin 2 → ℂ) (χ q γ : J → ℂ) (x : ℂ) (v : I → Fin 2 → ℂ)
    (Z : J → ℂ) (S T : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  x = twistTau ∧ (∀ i, x • b i + Ω *ᵥ v i = 0) ∧
  (∀ j, x * (γ j + twistCross row χ q b j) +
    twistCross row χ q (fun i => Ω *ᵥ v i) j + twistTau * Z j = 0) ∧
  Ω * S = twistTau • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
  Ω * T = twistTau • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem twist_complex_direction (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (row : J → I) (b : I → Fin 2 → ℂ) (χ q γ δ : J → ℂ) :
    twistComparison Ω row b χ q (γ - δ) twistTau (twistV Ω b) (-γ + δ)
      Ω.adjugate Ω.adjugate := by
  have hv (i : I) : Ω *ᵥ twistV Ω b i = -(twistTau • b i) := by
    rw [twistV, mulVec_neg, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, hΩ]
  have hs := mul_adjugate Ω
  rw [hΩ] at hs
  refine ⟨rfl, fun i => by rw [hv,add_neg_cancel],?_,hs,hs⟩
  intro j
  simp only [twistCross,hv,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply]
  ring

theorem twist_direction_unique (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (row : J → I) (b : I → Fin 2 → ℂ) (χ q γ δ : J → ℂ)
    (x : ℂ) (v : I → Fin 2 → ℂ) (Z : J → ℂ) (S T : Matrix (Fin 2) (Fin 2) ℂ)
    (given : twistComparison Ω row b χ q (γ - δ) x v Z S T) :
    x = twistTau ∧ v = twistV Ω b ∧ Z = -γ + δ ∧ S = Ω.adjugate ∧ T = Ω.adjugate := by
  have ht : twistTau ≠ 0 := Q484.Mixed.complexTorusPeriod_ne
  have hn : Ω.det ≠ 0 := hΩ.trans_ne ht
  obtain ⟨rfl',hv,hz,hs,ht'⟩ := given
  subst x
  obtain ⟨_,hv',hz',hs',_⟩ := twist_complex_direction Ω hΩ row b χ q γ δ
  have uniq (A : Matrix (Fin 2) (Fin 2) ℂ) (ha : Ω * A = twistTau • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
      A = Ω.adjugate := by
    have eq := congrArg (fun B => Ω.adjugate * B) (ha.trans hs'.symm)
    simp only [← mul_assoc,adjugate_mul,smul_mul_assoc,one_mul] at eq
    exact smul_right_injective _ hn eq
  have ev : v = twistV Ω b := by
    funext i
    have eq := congrArg (fun y => Ω.adjugate *ᵥ y) (add_left_cancel ((hv i).trans (hv' i).symm))
    simp only [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec] at eq
    exact smul_right_injective _ hn eq
  subst v
  refine ⟨rfl,rfl,?_,uniq S hs,uniq T ht'⟩
  funext j
  exact mul_left_cancel₀ ht (add_left_cancel ((hz j).trans (hz' j).symm))

#print axioms twist_direction_unique

theorem twist_det (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau) :
    Ω.adjugate.det = twistTau := by
  rw [Matrix.det_adjugate, Fintype.card_fin, show 2-1 = (1 : ℕ) by decide, pow_one,hΩ]

def twistStoppedVector (row col : J → I) (e : ℂ) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ δ : J → ℂ) :=
  markNormalized row col e 1 Ω.adjugate (fun i => (twistV Ω b i 0,twistV Ω b i 1))
    (-γ + δ) 0 0

theorem twist_stopped_coordinates (row col : J → I) (e : ℂ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (b : I → Fin 2 → ℂ) (γ δ : J → ℂ) :
    let w := twistStoppedVector row col e Ω b γ δ
    w .scalar = twistTau ∧ (∀ i a, w (.log i a) = (Ω.adjugate *ᵥ b i) a) ∧
    (∀ j, w (.center j) = γ j - δ j) ∧
    (∀ a c, w (.moving a c) = Ω.adjugate a c ∧ w (.fixed a c) = Ω.adjugate a c) := by
  refine ⟨twist_det Ω hΩ,?_,?_,fun _ _ => ⟨rfl,rfl⟩⟩
  · intro i a
    fin_cases a <;> simp [twistStoppedVector,markNormalized,markShift,twistV]
  · intro j
    simp [twistStoppedVector,markNormalized,markCentral,markDet,sub_eq_add_neg,add_comm]

variable [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem twist_scaled_stop (row col : J → I) (e : ℂ)
    (Ω : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : Ω.det = twistTau)
    (b : I → Fin 2 → ℂ) (γ δ : J → ℂ) (r d : ℕ)
    (hd : d = Fintype.card (MarkWord I J (2*r))) {B : ℕ} (hB : 0 < B) :
    ∃ j : ℕ → ℕ, Tendsto (fun t => stageSize d (level B d t) (j t)) atTop atTop ∧
      (∀ᶠ t in atTop, markStopped r d (twistStoppedVector row col e Ω b γ δ)
        (cutoff B t) (level B d t) (j t)) ∧
      ∀ᶠ t : ℕ in atTop, ∀ i < j t,
        cutoff B t i ≤ ((2^((stageSize d (level B d t) (j t))^4) : ℕ) : ℤ) ∧
        stageError d (level B d t) i ≤ ((2:ℝ)^(2*(stageSize d (level B d t) (j t))^5))⁻¹ := by
  exact Q484.Signed.choose_scaled_marked_sequence r d hd _
    ((twist_det Ω hΩ).trans_ne Q484.Mixed.complexTorusPeriod_ne) hB

#print axioms twist_complex_lift
#print axioms twist_complex_direction
#print axioms twist_stopped_coordinates
#print axioms twist_scaled_stop
end
end Q484.Height
