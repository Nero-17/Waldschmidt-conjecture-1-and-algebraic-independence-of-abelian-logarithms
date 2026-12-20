import Q484.HeightFull.OrbitCoverShiftPhase
namespace Q484.Height
open Matrix Q484.Readout Q484.Smooth Q484.Upper Q484.Arch
noncomputable section

variable {d N : ℕ} {G K : Type} [Group G] [Field K]
    (τ : K →+* ℂ) (χ : G → G →* Kˣ) (q : G → Fin d → ZMod N)
    (hq : Function.Bijective q) (hqmul : ∀ a b, q (a*b) = q a + q b)
    (hχ : ∀ a b, χ (a*b) = χ a * χ b)


variable [Fintype G] [DecidableEq G] [NeZero N]

include hqmul hχ in
theorem orbit_local_shift (J : ℕ) (M : Matrix (Fin d) (Fin d) ℂ)
    (b : Fin d → ℤ) (Z : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (bad : Finset G) (cost : ℕ) (ε : ℝ)
    (hc : bad.card * (jetIndices d J).card + Fintype.card (JetIndex d J) *
      (crossingRows N (-b)).card ≤ cost)
    (approx : ∃ L E : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ,
      Z.map τ = globalShiftLetter J
        (fun y => τ (globalShiftChar χ q hq (fun i => -(b i : ZMod N)) y : K))
        (M *ᵥ (fun i => -(b i : ℂ))) + L + E ∧
        L.rank ≤ bad.card * (jetIndices d J).card ∧ ∀ i j, ‖E i j‖ ≤ ε) :
    let reindex := fun x : JetIndex d J × (Fin d → Fin N) =>
      (x.1,(Equiv.ofBijective q hq).symm (fun i => ((x.2 i).val : ZMod N)))
    Nonempty (ShiftChart τ Z ((simplexSampleU τ χ J M q).submatrix id reindex) b cost ε) := by
  intro reindex
  choose φ hφ using orbit_shift_phase τ χ q hq hqmul hχ
  let ξ : (Fin d → ℤ) →+ (Fin d → ℂ) :=
    AddMonoidHom.mk' (fun a => M *ᵥ (fun i => (a i : ℂ))) (by
      intro a c
      rw [← Matrix.mulVec_add]
      apply congrArg (fun v => M *ᵥ v)
      funext i
      simp)
  refine ⟨{
    T := G, d := d, S := jetIndices d J, hS := ?_,
    e := globalJetOrder G d J, p := Equiv.refl G, φ := φ, z := fun _ => ξ,
    c := fun _ _ => 1, φ₀ := fun _ _ => 0, z₀ := fun _ a => simplexNode M (0 : Fin d → ZMod N) a,
    θ := fun _ => 0, w := fun _ => 0, hφ := fun _ => rfl, hz := fun _ => rfl,
    hc := fun _ _ => rfl, hθ := fun _ _ => sub_self _, hw := fun _ _ => sub_self _,
    column := ?_, bad := bad, cost := hc, selective := ?_ }⟩
  · intro a ha x hx
    exact (mem_jetIndices d J x).mpr (lt_of_le_of_lt
      (Finset.sum_le_sum (fun j _ => hx j)) ((mem_jetIndices d J a).mp ha))
  · ext i x
    have eq : q (reindex x).2 = (fun j => ((x.2 j).val : ZMod N)) :=
      (Equiv.ofBijective q hq).apply_symm_apply _
    have hz : simplexNode M (q (reindex x).2) x.1 =
        simplexNode M (0 : Fin d → ZMod N) x.1 + ξ (registerLift x) := by
      rw [eq]
      unfold simplexNode
      change _ = _ + M *ᵥ (fun j => ((registerLift x j : ℤ) : ℂ))
      rw [← Matrix.mulVec_add]
      apply congrArg (fun v => M *ᵥ v)
      funext j
      have hn : ((x.2 j).val : ZMod N).val = (x.2 j).val :=
        ZMod.val_natCast_of_lt (x.2 j).isLt
      simp only [Pi.add_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,hn,ZMod.val_zero,Nat.cast_zero,zero_add]
      change _ = _ + (((x.2 j).val : ℤ) : ℂ)
      rw [Int.cast_natCast,add_comm]
    change simplexP τ χ i.2 (reindex x).2 * jetCoeff (simplexNode M (q (reindex x).2) x.1)
      i.1.val = 1 * Complex.exp (0 + φ i.2 (registerLift x)) *
        jetCoeff (simplexNode M (0 : Fin d → ZMod N) x.1 + ξ (registerLift x)) i.1.val
    rw [hz,one_mul,zero_add,hφ]
    simp [simplexP,globalShiftChar,reindex,registerLift]
  · intro coeff
    have he : coeff = stationJetCoeff
        (fun y => τ (globalShiftChar χ q hq (fun i => -(b i : ZMod N)) y : K))
        (fun _ => M *ᵥ (fun i => -(b i : ℂ))) := by
      simp only [coeff,zero_add,hφ,ξ,AddMonoidHom.mk'_apply,Pi.neg_apply,Int.cast_neg]
    rw [he]
    exact approx

end
end Q484.Height
