import Q484.JointCrystal.Entry75JinDirection
namespace Q484.CompareFull
open Q484.JointCrystal Q484.Readout Q484.HeightGrid Q484.Crystal Q484.Criterion MvPolynomial
noncomputable section
set_option maxHeartbeats 2600000
variable {I J ι κ A K E : Type}

def jinOldSlot (ι κ : Type) : MarkParam I J → MarkParam (I ⊕ Option (Col ι κ)) J
  | .inl (.inl (i,b)) => .inl (.inl (.inl i,b))
  | .inl (.inr j) => .inl (.inr j)
  | .inr i => .inr (.inl i)

def jinDirectionSlot (I J : Type) (j : Option (Col ι κ)) : MarkParam (I ⊕ Option (Col ι κ)) J :=
  .inr (.inr j)

def jinSlots [Zero A] (z : MarkParam I J → A) (t : Option (Col ι κ) → A) :
    MarkParam (I ⊕ Option (Col ι κ)) J → A
  | .inl (.inl (.inl i,b)) => z (.inl (.inl (i,b)))
  | .inl (.inl (.inr _,_)) => 0
  | .inl (.inr j) => z (.inl (.inr j))
  | .inr (.inl i) => z (.inr i)
  | .inr (.inr j) => t j

theorem jinSlots_old [Zero A] (z : MarkParam I J → A) (t : Option (Col ι κ) → A) :
    jinSlots z t ∘ jinOldSlot ι κ = z := by
  funext x
  rcases x with ((⟨i,b⟩|j)|i) <;> rfl

theorem jinSlots_direction [Zero A] (z : MarkParam I J → A) (t : Option (Col ι κ) → A)
    (j : Option (Col ι κ)) : jinSlots z t (jinDirectionSlot I J j) = t j := rfl

theorem jinSlots_eval [CommRing A] [CommRing K] [CommRing E] (σ : K →+* E) (incl : A →+* E)
    (z : MarkParam I J → A) (t : Option (Col ι κ) → A) (p : MvPolynomial (MarkParam I J) K) :
    eval (incl ∘ jinSlots z t) (MvPolynomial.map σ (rename (jinOldSlot ι κ) p)) =
    eval (incl ∘ z) (MvPolynomial.map σ p) := by
  rw [map_rename,eval_rename,Function.comp_assoc,jinSlots_old]

def jinOldCol (ι κ : Type) : Col I J → Col (I ⊕ Option (Col ι κ)) J
  | .log i b => .log (.inl i) b
  | .center j => .center j
  | .scalar => .scalar
  | .moving a b => .moving a b
  | .fixed a b => .fixed a b

theorem jinSlots_shear [CommRing A] [Fintype J] [DecidableEq J]
    (row col : J → I) (z : MarkParam I J → A) (t : Option (Col ι κ) → A)
    (w : Col (I ⊕ Option (Col ι κ)) J → A) :
    shearLinear (Sum.inl ∘ row) (Sum.inl ∘ col) (jinSlots z t) w ∘ jinOldCol ι κ =
      shearLinear row col z (w ∘ jinOldCol ι κ) := by
  funext j
  cases j <;> rfl

theorem entry75JinSlots [Field K] [NumberField K] [Field A] [CharZero A]
    [Fintype (Col ι κ)] [DecidableEq (Col ι κ)] {d N : ℕ} (ix : Fin d ≃ Col ι κ)
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex ι κ → A) (B : Matrix (Fin 2) (Fin 2) A)
    (c c₀ : Cross ι κ A) (a : Node ι κ N) (hb : B.det = 1)
    {W : Type} {R : W → Type} [∀ v, Field (R v)]
    (σ : ∀ v, K →+* R v) (incl : ∀ v, A →+* R v) (z : MarkParam I J → A)
    (receiving : receivingJet p mp B c c₀ a =
      pureCoordinates (2 * degreeBound p) (jetDirection ι κ A)) :
    ∀ v i, eval (incl v ∘ jinSlots z (jinDirectionPoint p mp B c c₀ a)) (MvPolynomial.map (σ v)
      ((jinDirectionData ix (jinDirectionSlot I J) (2 * degreeBound p) K).coeff i)) =
      σ v (pureCoordinates (2 * degreeBound p) (jetDirection ι κ K ∘ ix) i) :=
  entry75JinDirection ix (jinDirectionSlot I J) p mp B c c₀ a hb σ incl _
    (jinSlots_direction z _) receiving

#print axioms jinSlots_eval
#print axioms jinSlots_shear
#print axioms entry75JinSlots
end
end Q484.CompareFull
