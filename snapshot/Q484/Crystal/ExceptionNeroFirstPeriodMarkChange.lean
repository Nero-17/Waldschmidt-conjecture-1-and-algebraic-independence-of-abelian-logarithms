import Q484.CrystalFull.Deuring72VeluPoints

namespace Q484.Crystal.NeroFirstCopy

theorem firstPeriodMarkChange {k : Type*} [Field k]
    (a b c d e A B C D E : k) (ha : a ≠ 0) (hc : c ≠ 0)
    (hA : A ≠ 0) (hC : C ≠ 0) (h : c^2 = a^3) (H : C^2 = A^3) :
    ∃ u r s t : k, u ≠ 0 ∧ ∀ x y z w : k,
      a*x+b = A*z+B → c*y+d*x+e = C*w+D*z+E →
      z = u^2*x+r ∧ w = u^3*y+s*x+t := by
  let u := (c/C)/(a/A)
  have hu : u^2 = a/A := by
    unfold u
    rw [div_pow, div_pow, h, H, ← div_pow, pow_succ]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 (div_ne_zero ha hA))
  have hv : u^3 = c/C := by
    rw [pow_succ,hu]
    exact mul_div_cancel₀ _ (div_ne_zero ha hA)
  refine ⟨u,(b-B)/A,(d-D*(a/A))/C,(e-D*((b-B)/A)-E)/C,
    div_ne_zero (div_ne_zero hc hC) (div_ne_zero ha hA),?_⟩
  intro x y z w hx hy
  rw [hu,hv]
  have hz : z = a/A*x+(b-B)/A := by
    apply mul_left_cancel₀ hA
    rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hA,mul_div_cancel₀ _ hA]
    linear_combination -hx
  refine ⟨hz,?_⟩
  rw [hz] at hy
  apply mul_left_cancel₀ hC
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hC,
    mul_div_cancel₀ _ hC,mul_div_cancel₀ _ hC]
  linear_combination -hy

#print axioms firstPeriodMarkChange

open Q484.CrystalFull WeierstrassCurve.Affine

theorem firstPeriodMarkCoordinates {L : Type*} [Field L] [DecidableEq L] [Infinite L]
    [IsAlgClosed L] {F V W : WeierstrassCurve.Affine L}
    [F.IsElliptic] [V.IsElliptic] [W.IsElliptic]
    [DecidableEq F.FunctionField] [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]
    (A : TraceAtlas F) (B : TraceAtlas V) (D : TraceAtlas W)
    (q : F.Point →+ V.Point) (β : F.Point →+ W.Point)
    [Fintype (Multiplicative q.ker)] [Finite q.ker]
    [Fintype (Multiplicative β.ker)] [Finite β.ker]
    (p : V.FunctionField →ₐ[L] F.FunctionField) (ep : tracePullEval A q p)
    (r : W.FunctionField →ₐ[L] F.FunctionField) (er : tracePullEval A β r)
    (dp : letI := p.toRingHom.toAlgebra
          Module.finrank V.FunctionField F.FunctionField = Nat.card q.ker)
    (dr : letI := r.toRingHom.toAlgebra
          Module.finrank W.FunctionField F.FunctionField = Nat.card β.ker)
    (hk : q.ker = β.ker) :
    ∃ u b s t : L, u ≠ 0 ∧ ∀ P : F.Point, q P ≠ 0 →
      affineCoords W (β P) false = u^2 * affineCoords V (q P) false + b ∧
      affineCoords W (β P) true = u^3 * affineCoords V (q P) true +
        s * affineCoords V (q P) false + t := by
  obtain ⟨a,b,c,d,e,ha,hc,h,hq⟩ := deuring72_velu_points A B q p ep dp
  obtain ⟨a',b',c',d',e',ha',hc',h',hb⟩ := deuring72_velu_points A D β r er dr
  obtain ⟨u,v,s,t,hu,hch⟩ := firstPeriodMarkChange a b c d e a' b' c' d' e'
    ha hc ha' hc' h h'
  refine ⟨u,v,s,t,hu,?_⟩
  intro P hp
  have hn : β P ≠ 0 := by
    change P ∉ β.ker
    rw [← hk]
    exact hp
  have sums (i : Bool) :
      (∑ j : Multiplicative q.ker, affineCoords F (P + (j.toAdd : F.Point)) i) =
      ∑ j : Multiplicative β.ker, affineCoords F (P + (j.toAdd : F.Point)) i := by
    let equiv : Multiplicative q.ker ≃ Multiplicative β.ker :=
      { toFun := fun x => Multiplicative.ofAdd ⟨x.toAdd.val, hk ▸ x.toAdd.property⟩
        invFun := fun x => Multiplicative.ofAdd ⟨x.toAdd.val, hk.symm ▸ x.toAdd.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.sum_equiv equiv _ _ (fun _ => rfl)
  exact hch _ _ _ _ ((hq P hp).1.symm.trans ((sums false).trans (hb P hn).1))
    ((hq P hp).2.symm.trans ((sums true).trans (hb P hn).2))
#print axioms firstPeriodMarkCoordinates
end Q484.Crystal.NeroFirstCopy
