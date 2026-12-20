import Q484.MixedFull.ReindexBeforeLift
import Q484.Smooth.GlobalShiftLetter

namespace Q484.Mixed
open Q484.Local Q484.Smooth Q484.Arch MvPolynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {F G V L : Type} [Field F] [NormedField L] [DecidableEq G] {d J : ℕ}

noncomputable def productJet {R : Type} [Zero R] (J : ℕ) (a : G → (Fin d → ℕ) → R) :=
  shiftedJet (jetIndices d J) (globalJetOrder G d J) 1 a

def productPerm (d J : ℕ) (π : Equiv.Perm G) :=
  Equiv.prodCongr (Equiv.refl (JetIndex d J)) π

theorem productJet_degree (a : G → (Fin d → ℕ) → MvPolynomial V F)
    (D : ℕ) (h : ∀ y j, (∑ t, j t) ≤ J → (a y j).totalDegree ≤ D)
    (i j : JetIndex d J × G) : (productJet J a i j).totalDegree ≤ D := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · apply h
    refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
    exact (Nat.le_succ _).trans i.1.property
  · simp

theorem productJet_close (a : G → (Fin d → ℕ) → F)
    (q : G → (Fin d → ℕ) → MvPolynomial V F) (π : Equiv.Perm G)
    (σ : F →+* L) (x : V → L) (bad : Finset G) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ y ∉ bad, ∀ j, (∑ t, j t) ≤ J →
      ‖σ (a y j) - eval x (MvPolynomial.map σ (q (π y) j))‖ ≤ ε) :
    let sample := ((waveShear (productPerm d J π) (productJet J q)).map
      (MvPolynomial.map σ)).map (eval x)
    ∀ i ∉ (Finset.univ (α := JetIndex d J)) ×ˢ bad, ∀ j,
      ‖σ (productJet J a i j) - sample i j‖ ≤ ε := by
  intro sample i hi j
  have hb : i.2 ∉ bad := fun hin => hi (Finset.mem_product.mpr ⟨Finset.mem_univ _,hin⟩)
  simp only [sample, Matrix.map_apply, waveShear, Matrix.submatrix_apply, productPerm,
    Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, productJet, shiftedJet, Matrix.of_apply,
    globalJetOrder, Equiv.coe_fn_mk, Equiv.Perm.one_apply, Equiv.apply_eq_iff_eq]
  split
  · next he =>
      have hj : j.2 ∉ bad := he.1 ▸ hb
      apply h _ hj
      refine (Finset.sum_le_sum (fun t _ => Nat.sub_le (i.1.val t) (j.1.val t))).trans ?_
      exact (Nat.le_succ _).trans i.1.property
  · simpa using hε

#print axioms productJet_close
end Q484.Mixed

