import Q484.JointCrystal.ManyNodeAllFrequency
namespace Q484.JointCrystal
open Q484.Smooth Q484.Arch Q484.Readout Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {d N : ℕ} [NeZero N] [NeZero d]
local notation "G" => Multiplicative (Fin d → ZMod N)

theorem manyNodeAllError {K : Type} [Field K]
    (M : Matrix (Fin d) (Fin d) (ZMod N)) (hM : IsUnit M)
    (D : Matrix (Fin d) (Fin d) ℂ) (u : Fin d → ℤ)
    (κ : (ZMod N)ˣ) (τ : K →+* ℂ) (ζ : K) (hζ : τ ζ = ZMod.stdAddChar κ.val)
    (χ : G → G →* Kˣ)
    (hχ : ∀ x y : G, (χ x y : K) = ζ ^ (∑ j, x.toAdd j * y.toAdd j).val)
    (J : ℕ) (U : Fin d → Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ) (cost : Fin d → ℕ)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ)
    (hv : ∀ l i j, ‖globalShiftLetter J (manyNodeAxisPhase M hM u l)
      (manyNodeAxisFlow D u l) i j‖ + δ ≤ B)
    (h : ∀ l, ∃ H E, U l = globalShiftLetter J (manyNodeAxisPhase M hM u l)
      (manyNodeAxisFlow D u l) + H + E ∧ H.rank ≤ cost l ∧ ∀ i j, ‖E i j‖ ≤ δ) :
    ∃ H E, (Finset.univ.toList.map U).prod =
      globalShiftLetter J (fun y => τ (globalShiftChar χ (curveBoxDual M hM κ)
        (curveBoxDual_bijective M hM κ) (fun i => (u i : ZMod N)) y : K))
        (D *ᵥ (fun i => (u i : ℂ))) + H + E ∧
      H.rank ≤ ∑ l, cost l ∧ ∀ i j, ‖E i j‖ ≤
        (Fintype.card (JetIndex d J × G) : ℝ)^d * (d + 1 : ℕ) * B^d * δ := by
  obtain ⟨hp,hw⟩ := manyNodeAllFrequency M hM D u κ τ ζ hζ χ hχ
  have hlen : (Finset.univ : Finset (Fin d)).toList.length = d := by simp
  obtain ⟨l,w,he⟩ := List.exists_cons_of_ne_nil
    (show (Finset.univ : Finset (Fin d)).toList ≠ [] from by
      intro hn
      rw [hn,List.length_nil] at hlen
      exact NeZero.ne d hlen.symm)
  have t := manyNodeShiftWordError J (manyNodeAxisPhase M hM u) (manyNodeAxisFlow D u)
    U cost hB hd hv h l w
  dsimp only at t
  rw [← he,hp,hw,Finset.sum_map_toList,hlen] at t
  exact t

#print axioms manyNodeAllError
end
end Q484.JointCrystal
