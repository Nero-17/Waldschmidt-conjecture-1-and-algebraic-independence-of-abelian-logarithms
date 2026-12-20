import Q484.Crystal.PairRealFourN7
namespace Q484.Crystal
open Q484.CrystalFull NeroFirstCopy Q484.JointCrystal Q484.MixedSlots Q484.Height
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 2000000
variable {F K D α : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra F K] [Ring D] [Algebra ℚ D]

def PairRealFourDataN7 (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : Frame K) (P₀ : Frame ℂ) : Prop :=
  ∀ goal : Prop, (∀
    (Λ q : ℤ × ℤ →+ ℂ)
    (Λ' q' : Fin 4 → ℤ × ℤ →+ ℂ)
    (inj : ∀ l, Function.Injective (Λ' l))
    (hΩ : (!![Λ (1,0),Λ (0,1);q (1,0),q (0,1)] : M₂).det = 2 * Real.pi * Complex.I)
    (hΩ' : ∀ l, (!![Λ' l (1,0),Λ' l (0,1);q' l (1,0),q' l (0,1)] : M₂).det = 2 * Real.pi * Complex.I)
    (A : Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (R : Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)

    (scale : ∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l : ℚ) • B l)
    (idx : ∀ l, (R l).det = (firstQuotientScale l : ℤ)^2)
    (lift : ∀ (l : Fin 4), ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l : F)*A l 0 0) * Λ (x,y) =
      Λ' l (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y))
    (b : ∀ l, A l 0 1 = 0)
    (G : Type) (H : Fin 4 → Type)
    [AddCommGroup G] [∀ l, AddCommGroup (H l)]
    (ex : ℂ × ℂ →+ G) (ey : ∀ l, ℂ × ℂ →+ H l)
    (df : Fin 4 → (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ))
    (per : ∀ (l : Fin 4) z, ex z = 0 → ey l (df l z) = 0)
    (col₀ : ∀ l, df l (1,0) = (algebraMap F ℂ ((firstQuotientScale l : F)*A l 0 0),
        algebraMap F ℂ ((firstQuotientScale l : F)*A l 1 0)))
    (col₁ : ∀ l, df l (0,1) = (0,algebraMap F ℂ ((firstQuotientScale l : F)*A l 1 1)))
    (source : ∀ v, ex (Λ v,q v) = 0)
    (target : ∀ l z r, ey l (z,r) = 0 ↔ ∃ v, Λ' l v = z ∧ q' l v = r)
    (V : Fin 4 → Frame K)
    (natural : ∀ l, V l * ((firstQuotientScale l : F) • A l).map (algebraMap F K) =
      ρ (firstQuotientArrow (2*ζ+1) j l) * U)
    (fixed : firstFixedWindows (m := 1) (fun l => V l.2) (2 * Real.pi * Complex.I)
      (fun l => !![Λ' l.2 (1,0),Λ' l.2 (0,1);q' l.2 (1,0),q' l.2 (0,1)])
      P₀ (fun l => A l.2) (fun l => B l.2) (algebraMap F K)), goal) → goal

theorem pairRealFourInputN7 (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K) (P₀ : Frame ℂ)
    (data : ∀ i, PairRealFourDataN7 (F := F) R ζ j (U i) P₀) :
    PairRealMarkInputN7 (F := F) R ζ j U P₀ := by
  intro i
  refine data i _ ?_
  intro Λ q Λ' q' inj hΩ hΩ' A B T scale idx lift b G H instG instH ex ey df per col₀ col₁ source target V natural fixed
  exact pairRealFourN7 R ζ j (U i) P₀ Λ q Λ' q' inj hΩ hΩ' A B T scale idx lift b G H
    ex ey df per col₀ col₁ source target V natural fixed

theorem pairRealFourMarkN7 [DecidableEq α]
    (R : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K) (P₀ : Frame ℂ)
    (data : ∀ i, PairRealFourDataN7 (F := F) R ζ j (U i) P₀) :
    ∀ i : α, let t : Finset α := {i}
      ∃ (r : Fin t.card ≃ ↥t) (P : Fin t.card → Frame ℂ) (P' : Fin t.card × Fin 4 → Frame ℂ)
        (A : Fin t.card × Fin 4 → Frame F) (B : Fin t.card × Fin 4 → Frame ℚ),
        (∀ l, (P l).det = 2 * Real.pi * Complex.I) ∧ (∀ l, (A l).det = 1) ∧
        (∀ l, (B l).det = 1) ∧
        (∀ l, (A l).map (algebraMap F ℂ) * P l.1 = P' l * (B l).map (algebraMap ℚ ℂ)) ∧
        ∃ V : Fin t.card × Fin 4 → Frame K,
          (∀ l, V l * ((firstQuotientScale l.2 : F) • A l).map (algebraMap F K) =
            R (firstQuotientArrow (2*ζ+1) j l.2) * U (r l.1)) ∧
          firstFixedWindows V (2 * Real.pi * Complex.I) P' P₀ A B (algebraMap F K) := by
  exact pairRealMarkThreeN7 (F := F) R ζ j U P₀ (pairRealFourInputN7 R ζ j U P₀ data)

#print axioms pairRealFourInputN7
#print axioms pairRealFourMarkN7
end Q484.Crystal
