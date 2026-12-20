import Q484.HeightComplex.FactorModeBasis
import Q484.HeightComplex.FrameGrid

namespace Q484.Height.ComplexFactor
open MarkedProjection Q484.FourierCut
open scoped Matrix
noncomputable section
set_option maxHeartbeats 1000000
variable {d : ℕ} {I : Type} {K : I → Type} {L : Type} [Field L]
  (e : AnalyticIndex K ≃ Fin d) (χ q : ∀ i, K i → ℂ)
  (P : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)

def periodForms : FrameForms K d where
  x := (LinearMap.proj (e none)).comp (analyticFormsMap P s)
  z i := (LinearMap.proj (logIndex e i 0)).comp (analyticFormsMap P s)
  t i := (LinearMap.proj (logIndex e i 1)).comp (analyticFormsMap P s)
  γ i j := (LinearMap.proj (centerIndex e i j)).comp (analyticFormsMap P s)

def standardFrame (l : Fin d) : Frame K L where
  scalar := (Pi.single l 1 : Fin d → L) (e none)
  z i := (Pi.single l 1 : Fin d → L) (logIndex e i 0)
  t i := (Pi.single l 1 : Fin d → L) (logIndex e i 1)
  alpha i j := (Pi.single l 1 : Fin d → L) (centerIndex e i j)

theorem frame_axes (τ : L →+* ℂ) (hP : IsUnit P.det) :
    let A := periodForms e P s
    let M := jetSymbol (algebraicMatrix e χ q P s)
    let a := standardFrame (L := L) e
    (∀ l, A.x (symbolDirections M l) = τ (a l).scalar) ∧
    (∀ i l, A.z i (symbolDirections M l) = τ ((a l).z i)) ∧
    (∀ i l, A.t i (symbolDirections M l) = τ ((a l).t i)) ∧
    (∀ i j l, A.γ i j (symbolDirections M l) =
      τ ((a l).alpha i j) - χ i j * τ ((a l).z i) + q i j * τ ((a l).t i)) := by
  intro A M a
  have he (l : Fin d) (j : AnalyticIndex K) :
      shearRow e χ q j (P *ᵥ flipLabel s (symbolDirections M l)) =
        τ ((Pi.single l 1 : Fin d → L) (e j)) := by
    rw [← algebraic_apply]
    have h := congrFun (jetSymbol_axis _ (algebraic_unit e χ q P s hP) l) (e j)
    refine h.trans ?_
    simp [Pi.single_apply]
  have hz (i : I) (l : Fin d) : A.z i (symbolDirections M l) = τ ((a l).z i) :=
    he l (some (.inl (i,0)))
  have ht (i : I) (l : Fin d) : A.t i (symbolDirections M l) = τ ((a l).t i) :=
    he l (some (.inl (i,1)))
  refine ⟨fun l => he l none, hz, ht, ?_⟩
  intro i j l
  have h := he l (some (.inr ⟨i,j⟩))
  change A.γ i j (symbolDirections M l) + χ i j * A.z i (symbolDirections M l) -
    q i j * A.t i (symbolDirections M l) = τ ((a l).alpha i j) at h
  rw [hz,ht] at h
  rw [← h]
  ring

end
end Q484.Height.ComplexFactor

