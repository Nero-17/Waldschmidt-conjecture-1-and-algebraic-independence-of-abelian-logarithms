import Q484.Upper.RegisterGrid
import Q484.JointCrystal.PairIdealMoveN6

namespace Q484.JointCrystal
open Q484.Upper Q484.Smooth Q484.Mixed Q484.Arch Q484.CompareFull Matrix
open scoped Classical
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8192

private theorem pairMoveMulN7 {A B C : Type} [Fintype B]
    (P : Matrix A B ℂ) (Q : Matrix B C ℂ)
    (a : Equiv.Perm A) (b : Equiv.Perm B) (c : Equiv.Perm C) :
    P.submatrix a b * Q.submatrix b c = (P * Q).submatrix a c := by
  ext i j
  exact Equiv.sum_comp b (fun t => P (a i) t * Q t (c j))

private theorem pairMoveOneN7 {X : Type} [DecidableEq X] (p : Equiv.Perm X) :
    (1 : Matrix X X ℂ).submatrix p p = 1 := by
  ext i j
  simp [Matrix.one_apply]

variable {Ξ X σ D κ W : Type} [Fintype X] [DecidableEq X]
    [Fintype σ] [DecidableEq σ] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W]
    {k₃ m J d₀ N n₀ : ℕ} [NeZero N] {full : Finset σ}
    {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]

noncomputable def pairRegisterMoveN7
    (u : RegisterGrid Ξ X D κ W k₃ m J d₀ N full q) (p : Equiv.Perm X) :
    RegisterGrid Ξ X D κ W k₃ m J d₀ N full q where
  U₀ j := (u.U₀ j).submatrix p p
  M := u.M
  cost := u.cost
  bound := u.bound
  grid := by
    intro b hb Y
    obtain ⟨i,r,h,hi,hr,hw⟩ := u.grid hb
    refine ⟨i.submatrix (Equiv.refl Y) p,r.submatrix p (Equiv.refl Y),?_,
      fun x y => hi x (p y),fun x y => hr (p x) y,?_⟩
    · rw [pairMoveMulN7,h,pairMoveOneN7]
    · intro w
      have e : (w.map (fun j => (u.U₀ j).submatrix p p)).prod =
          (w.map u.U₀).prod.submatrix p p := by
        induction w with
        | nil => simp only [List.map_nil,List.prod_nil,pairMoveOneN7]
        | cons j w ih =>
          simp only [List.map_cons,List.prod_cons,ih,pairMoveMulN7]
      rw [e,pairMoveMulN7,pairMoveMulN7]
      exact hw w

theorem pairRegisterLabelN7 {d k J₀ : ℕ} {G β K : Type}
    [Group G] [Fintype G] [DecidableEq G] [Field K] [CharZero K]
    (u : RegisterGrid Ξ (JetIndex d J₀ × G) D κ W k₃ m J d₀ N full q)
    (j : Ξ) (τ : K →+* ℂ) (χ : Fin k × β → G → G →* Kˣ)
    (phase : Fin k × β → G → Fin d → ZMod N) (hq : ∀ a, Function.Bijective (phase a))
    (U : Fin k × β → Matrix (Fin d) (Fin d) ℂ)
    (r : Fin k × β) (v : BoundedFrequency d m)
    (π : Equiv.Perm G) (label : G → Fin d → ZMod N)
    (pairing : ∀ b g, τ (χ r b g : K) = ZMod.stdAddChar (dotProduct (phase r b) (label g)))
    (base : u.U₀ j = frequencyIdeal τ χ phase hq U J₀ r v) :
    (pairRegisterMoveN7 u (productPerm d J₀ π)).U₀ j =
    globalShiftLetter J₀
      (fun g => (ZMod.stdAddChar (dotProduct (fun i => -(v.val i : ZMod N)) (label (π g))) : ℂ))
      (U r *ᵥ (fun i => -(v.val i : ℂ))) := by
  rw [pairIdealFrequencyMoveN6 τ χ phase hq U J₀ r v π label pairing,← base]
  rfl

#print axioms pairRegisterLabelN7
end Q484.JointCrystal
