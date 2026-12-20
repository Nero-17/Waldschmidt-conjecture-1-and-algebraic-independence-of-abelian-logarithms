import Q484.MixedSlots.ThreeGridPlaceReadN6
import Q484.MixedFull.DeletedRows
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
theorem threeGridPlaceErrorN6 {F K E V ι G : Type} [Field F] [Field K] [Field E] [Algebra F K]
    [Fintype G] [DecidableEq G] {d : ℕ} (J : ℕ)
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (π : Equiv.Perm G) {L : Type} [NormedField L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (h : ∀ y ∉ bad, ∀ j, (∑ t, j t) ≤ J →
      ‖σ (a y j) - eval₂Hom (eval₂Hom (ρ.comp u) (fun i => σ (values (π y) i)))
        (fun b => ρ (Γ b)) (P j)‖ ≤ (2:ℝ)^(-40 * scale)) :
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by
  intro raw sample
  have base : ρ.comp u = σ.comp (algebraMap F K) := RingHom.ext compat
  rw [base] at h
  have hs := threeGridPlaceReadN6 J values P π σ (fun b => ρ (Γ b))
  let rows := (Finset.univ (α := JetIndex d J)) ×ˢ bad
  have count : rows.card = Fintype.card (JetIndex d J) * bad.card := by simp [rows]
  rw [← count]
  apply deleted_rows σ (productJet J a) sample rows (by positivity)
  intro i hi j
  have hb : i.2 ∉ bad := fun hin => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _,hin⟩)
  unfold sample raw
  rw [hs]
  simp only [productJet,shiftedJet,Matrix.of_apply,globalJetOrder,Equiv.coe_fn_mk,Equiv.Perm.one_apply]
  by_cases he : i.2 = j.2 ∧ j.1.val ≤ i.1.val
  ·   simp only [he,if_true]
      apply h _ (he.1 ▸ hb)
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
  · simp only [he,if_false,map_zero,sub_zero,norm_zero]
    positivity
#print axioms threeGridPlaceErrorN6
end Q484.ChartPhysical

