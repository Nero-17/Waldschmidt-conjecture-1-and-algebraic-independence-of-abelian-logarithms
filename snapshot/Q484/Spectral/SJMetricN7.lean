import Q484.Spectral.ImageTarget
namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section
variable {T : ImageTarget}
theorem sjDistCommN7 (h : T.ordinary) (a b : T.Y) : T.dist a b = T.dist b a := by
  let x : Fin 2 → T.Y := ![a,b]
  let f : Finset (Fin 2) → ℝ := fun I => T.cost (Fin 2) x
    (fun u => u ∈ I → ZMod 2) (fullDiagonal (I : Set (Fin 2)) (ZMod 2))
  exact (h.wire x 0 1 (by decide)).symm.trans
    ((congrArg f (show ({0,1} : Finset (Fin 2)) = {1,0} by decide)).trans
      (h.wire x 1 0 (by decide)))

theorem sjDistTriangleN7 (h : T.ordinary) (a b c : T.Y) :
    T.dist a c ≤ T.dist a b + T.dist b c := by
  let x : Fin 2 → T.Y := ![a,b]
  let y : Fin 2 → T.Y := ![a,c]
  let I : Finset (Fin 2) := {0,1}
  let D := fun i : Fin 2 => i ∈ I → ZMod 2
  have hc : Fintype.card (D 1) = 2 := by
    have hm : (1 : Fin 2) ∈ I := by simp [I]
    let e : D 1 ≃ ZMod 2 := ⟨fun f => f hm, fun z _ => z,
      fun f => by funext t; rfl, fun z => rfl⟩
    exact (Fintype.card_congr e).trans (ZMod.card 2)
  have u := h.transport (Fin 2) x y D _ (fullDiagonal_ne_zero (I : Set (Fin 2)) (ZMod 2))
  have hx : T.cost (Fin 2) x D (fullDiagonal (I : Set (Fin 2)) (ZMod 2)) = T.dist a b :=
    h.wire x 0 1 (by decide)
  have hy : T.cost (Fin 2) y D (fullDiagonal (I : Set (Fin 2)) (ZMod 2)) = T.dist a c :=
    h.wire y 0 1 (by decide)
  rw [hx, hy, Fin.sum_univ_two, hc] at u
  simpa [x, y, h.self, div_self (Real.log_pos (show (1 : ℝ) < 2 by norm_num)).ne'] using u

#print axioms sjDistCommN7
#print axioms sjDistTriangleN7
end
end Q484.Spectral
