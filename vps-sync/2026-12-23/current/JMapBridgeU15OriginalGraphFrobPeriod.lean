import Q484.Crystal.FrobDescent

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing MvPolynomial

/- U15comm 2782–84：以原局部环 O、特殊纤维 D、原图 U 和原剩余次数 r₀
实例化。由实际剩余域提供特征与代数性，由原次数提供 hr₀。最后一项直接
供 u15MarkedPointAction.fixed 使用。若再取正倍数，只同步扩大特殊纤维
和 F(0) 的定义域，2874–80 的原 p 次算子保持不变。 -/
theorem u15OriginalGraphFrobPeriod {O : Type*} [CommRing O] [IsLocalRing O]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p]
    [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (D : WeierstrassCurve (ResidueField O)) (U : Bool × Bool → MvPolynomial Bool O)
    (r₀ : ℕ) (hr₀ : 0 < r₀) :
    ∃ n : ℕ, 0 < n ∧ r₀ ∣ n ∧ ∀ l : ℕ, 0 < l →
      D.a₁ ^ (p ^ (n*l)) = D.a₁ ∧ D.a₂ ^ (p ^ (n*l)) = D.a₂ ∧
      D.a₃ ^ (p ^ (n*l)) = D.a₃ ∧ D.a₄ ^ (p ^ (n*l)) = D.a₄ ∧
      D.a₆ ^ (p ^ (n*l)) = D.a₆ ∧
      ∀ t m, residue O ((U t).coeff m) = (residue O ((U t).coeff m)) ^ (p ^ (n*l)) := by
  classical
  let curve : Finset (ResidueField O) := {D.a₁,D.a₂,D.a₃,D.a₄,D.a₆}
  let graph := Finset.univ.biUnion fun t : Bool × Bool =>
    (U t).support.image fun m => residue O ((U t).coeff m)
  obtain ⟨q,hq,h⟩ := common_frob_period p (curve ∪ graph)
  have mult (x : ResidueField O) (hx : x ∈ curve ∪ graph) (j : ℕ) :
      x ^ (p ^ (j*q)) = x := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,pow_add,pow_mul,ih,h x hx]
  refine ⟨r₀*q,Nat.mul_pos hr₀ hq,dvd_mul_right _ _,?_⟩
  intro l _
  have fixed (x : ResidueField O) (hx : x ∈ curve ∪ graph) :
      x ^ (p ^ (r₀*q*l)) = x := by
    rw [Nat.mul_right_comm r₀ q l]
    exact mult x hx (r₀*l)
  have hc (x : ResidueField O) (hx : x ∈ curve) :=
    fixed x (Finset.mem_union_left graph hx)
  refine ⟨hc _ (by simp [curve]),hc _ (by simp [curve]),hc _ (by simp [curve]),
    hc _ (by simp [curve]),hc _ (by simp [curve]),?_⟩
  intro t m
  by_cases hm : m ∈ (U t).support
  · exact (fixed _ (Finset.mem_union_right curve (Finset.mem_biUnion.mpr
      ⟨t,Finset.mem_univ _,Finset.mem_image.mpr ⟨m,hm,rfl⟩⟩))).symm
  · rw [MvPolynomial.notMem_support_iff.mp hm,map_zero,zero_pow
      (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]

#print axioms u15OriginalGraphFrobPeriod
end Q484.CrystalFull
