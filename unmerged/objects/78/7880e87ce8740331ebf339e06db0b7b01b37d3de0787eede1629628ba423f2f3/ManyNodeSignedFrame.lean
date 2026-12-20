import Q484.JointCrystal.ManyNodeFrameExact
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.FourierCut
open scoped Matrix
noncomputable section
variable {d : ℕ} {I : Type} {K : I → Type} {L : Type} [Field L]
  (e : AnalyticIndex K ≃ Fin d) (χ q : ∀ i, K i → ℂ)
  (P : Matrix (Fin d) (Fin d) ℂ) (s : Fin d → Bool)

def signedAxis (l j : Fin d) : L :=
  if s j then -(Pi.single l 1 : Fin d → L) j else (Pi.single l 1 : Fin d → L) j

def signedFrame (l : Fin d) : Frame K L where
  scalar := (signedAxis (L := L) s l) (e none)
  z i := (signedAxis (L := L) s l) (logIndex e i 0)
  t i := (signedAxis (L := L) s l) (logIndex e i 1)
  alpha i j := (signedAxis (L := L) s l) (centerIndex e i j)

theorem signedFrameAxes (τ : L →+* ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ l, algebraicMatrix e χ q P s *ᵥ symbolDirections M l = flipLabel s (Pi.single l 1)) :
    let A := periodForms e P s
    let a := signedFrame (L := L) e s
    (∀ l, A.x (symbolDirections M l) = τ (a l).scalar) ∧
    (∀ i l, A.z i (symbolDirections M l) = τ ((a l).z i)) ∧
    (∀ i l, A.t i (symbolDirections M l) = τ ((a l).t i)) ∧
    (∀ i j l, A.γ i j (symbolDirections M l) =
      τ ((a l).alpha i j) - χ i j * τ ((a l).z i) + q i j * τ ((a l).t i)) := by
  intro A a
  have he (l : Fin d) (j : AnalyticIndex K) :
      shearRow e χ q j (P *ᵥ flipLabel s (symbolDirections M l)) =
        τ ((signedAxis (L := L) s l) (e j)) := by
    rw [← algebraic_apply]
    have h := congrFun (hM l) (e j)
    refine h.trans ?_
    simp [Pi.single_apply,signedAxis,flipLabel,apply_ite τ]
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
end Q484.JointCrystal
