import Q484.MixedSlots.ThreeGridZeroRawEnvelopeN7
import Q484.CrystalFull.JetHeightMany
namespace Q484.MixedSlots
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.ChartPhysical MvPolynomial
open Q484.CrystalFull
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6400
variable {K L Ω ι V σ : Type} [Field K] [NumberField K] [Field L] [Algebra L K]
    [Fintype ι] [Fintype V] [Fintype σ] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L)

def threeGridZeroRawF (s : Ω × JetIndex d (J+1) × (V →₀ ℕ)) :
    MvPolynomial (ι × Fin 3) K :=
  MvPolynomial.rename (fun i : ι × Fin 3 => (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2))
    (MvPolynomial.map (algebraMap L K)
      ((threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q s.1) s.2.1.val).coeff s.2.2))

theorem threeGridZeroTransportIdN7 (c : ι → σ) (P W : σ → Polynomial K) (u : K)
    (f : MvPolynomial (ι × Fin 3) K) : jetManyTransport c P W f u 0 = f := by
  simp only [jetManyTransport, transportPolynomial, Nat.zero_add, Finset.sum_range_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul, Function.iterate_zero_apply]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,hp,rename_X,aeval_X]; rfl

theorem threeGridZeroRawEvalN7 (c : ι → σ) (P W : σ → Polynomial K) (u : K)
    (z : ι × Fin 3 → K) (s : Ω × JetIndex d (J+1) × (V →₀ ℕ)) :
    eval z (jetManyTransport c P W (threeGridZeroRawF J r₁ r₂ g₂ q s) u 0) =
    eval₂Hom (algebraMap L K) (fun i : ι × Fin 3 => z (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2))
      ((threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q s.1) s.2.1.val).coeff s.2.2) := by
  rw [threeGridZeroTransportIdN7, threeGridZeroRawF, eval_rename]
  generalize ((threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q s.1) s.2.1.val).coeff s.2.2) = f
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp,map_X,eval_X,eval₂Hom_X',Function.comp_apply]

theorem threeGridZeroRawTransferN7 {G : Type} [DecidableEq G]
    (c : ι → σ) (P W : σ → Polynomial K) (u : K)
    (z : G → ι × Fin 3 → K) (cost limit : ℝ) :
    let values := fun y (i : ι × Fin 3) => z y (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2)
    let Q := fun s => jetManyTransport c P W (threeGridZeroRawF J r₁ r₂ g₂ q s) u 0
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y))
        (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    jointEnvelope (K:=K) (fun x => ∃ y s, eval (z y) (Q s) = x) cost →
    (∀ (φ : K →+* ℂ) s y, ‖φ (eval (z y) (Q s))‖ ≤ (2:ℝ)^limit) →
    jointEnvelope (K:=K) (fun x => ∃ t i j m, (raw t i j).coeff m = x) cost ∧
      ∀ t (φ : K →+* ℂ) i j m, ‖φ ((raw t i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  intro values Q raw joint bound
  refine threeGridZeroRawEnvelopeN7 J r₁ r₂ g₂ q values cost limit ?_ ?_
  · refine joint.mono ?_ le_rfl
    rintro x ⟨y,t,a,ha,m,rfl⟩
    let s : Ω × JetIndex d (J+1) × (V →₀ ℕ) := (t,⟨a,Nat.lt_succ_of_le ha⟩,m)
    exact ⟨y,s,threeGridZeroRawEvalN7 J r₁ r₂ g₂ q c P W u (z y) s⟩
  · intro φ y t a ha m
    let s : Ω × JetIndex d (J+1) × (V →₀ ℕ) := (t,⟨a,Nat.lt_succ_of_le ha⟩,m)
    have h := bound φ s y
    unfold Q at h
    rw [threeGridZeroRawEvalN7] at h
    exact h

#print axioms threeGridZeroRawEvalN7
#print axioms threeGridZeroRawTransferN7
end
end Q484.MixedSlots
