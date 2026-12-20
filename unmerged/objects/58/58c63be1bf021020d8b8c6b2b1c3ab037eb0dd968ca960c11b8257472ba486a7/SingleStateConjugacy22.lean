import Q484.CompareFull.LocalModelEval
namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false


def singleStatePerm22 (T Y I G A : Type) [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
    [Fintype T] [Fintype Y] [DecidableEq T] [DecidableEq Y] (π : Equiv.Perm (A × G)) :
    Equiv.Perm (Y × ((T × (I → G)) × (I → A))) :=
  let e := originalEquiv T Y I G A
  e.trans (((Equiv.refl T).prodCongr ((Equiv.refl Y).prodCongr
    (Equiv.arrowCongr (Equiv.refl I) π))).trans e.symm)

theorem singleStateConjugacy22 {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (π : Equiv.Perm (JetIndex d J₀ × G)) :
    let e := singleStatePerm22 (RetainedBox full m J) (Subtype P) (Fin k × β) G (JetIndex d J₀) π
    let Z := modelReplacement P full m J J₀ left w χ ζ q
    let Z' := modelReplacement P full m J J₀ (fun r u => (left r u).submatrix π π) w χ ζ q
    (∀ a, Z' a = (Z a).submatrix e e) ↔
      (∀ b : UnitSign, Z (.inr b) = (Z (.inr b)).submatrix e e) := by
  intro e Z Z'
  constructor
  · exact fun h b => h (.inr b)
  intro h a
  cases a with
  | inr b => exact h b
  | inl t =>
    apply Matrix.ext
    intro i j
    simp [Z',Z,modelReplacement,e,singleStatePerm22,Equiv.arrowCongr]

#print axioms singleStateConjugacy22
end
end Q484.CompareFull
