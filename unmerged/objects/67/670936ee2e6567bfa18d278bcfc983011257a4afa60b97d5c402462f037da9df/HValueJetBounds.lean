import Q484.HeightFull.HValueJetCoset
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull Q484.HeightDisk
set_option maxHeartbeats 1200000
variable {k F L : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    [NormedField L] [IsUltrametricDist L]

theorem jet_torsion_xyz (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (b : D.toAffine.Point → F) (law : JetModelSlopeLaw D E e b)
    (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (g : F →+* L) (pos : 0 < N) (h : ¬ p ∣ N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (h1 : ‖g E.a₁‖ ≤ 1) (h2 : ‖g E.a₂‖ ≤ 1) (h3 : ‖g E.a₃‖ ≤ 1)
    (h4 : ‖g E.a₄‖ ≤ 1) (h6 : ‖g E.a₆‖ ≤ 1)
    (hx : ∀ P, N • P = 0 → P ≠ 0 → ‖g (affineCoords E.toAffine (jetLabelPoint e P) false)‖ ≤ 1)
    (T : D.toAffine.Point) (ht : N • T = 0) (nt : T ≠ 0) :
    let x := affineCoords E.toAffine (jetLabelPoint e T) false
    let y := affineCoords E.toAffine (jetLabelPoint e T) true
    ‖g (x + E.b₂/12)‖ ≤ (p:ℝ)^2 ∧ ‖g (2*y+E.a₁*x+E.a₃)‖ ≤ 1 ∧ ‖g (b T)‖ ≤ (p:ℝ) := by
  have add {u v : L} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u+v‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hu hv)
  have mul {u v : L} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : ‖u*v‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hu (norm_nonneg _) hv
  have pow {u : L} (hu : ‖u‖ ≤ 1) (n : ℕ) : ‖u^n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hu
  have four : ‖(4:L)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one L 4
  have hb : ‖g E.b₂‖ ≤ 1 := by
    rw [WeierstrassCurve.b₂,map_add,map_pow,map_mul,map_ofNat]
    exact add (pow h1 _) (mul four h2)
  have short (P) (kill : N • P = 0) (np : P ≠ 0) :
      ‖g (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12)‖ ≤ (p:ℝ)^2 := by
    rw [map_add,map_div₀,map_ofNat]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((hx P kill np).trans (one_le_pow₀ (by exact_mod_cast hp.out.one_le))) (norm_b₂_div_twelve p _ hb))
  refine ⟨short T ht nt,?_,jet_torsion_b_bound D E e b law p g pos h card short T ht nt⟩
  have nz : jetLabelPoint e T ≠ 0 := by
    rw [jetLabelPoint_val e T ht]
    intro he
    have eq : e.symm ⟨T,ht⟩ = 0 := Subtype.ext he
    exact nt (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have xx := hx T ht nt
  generalize jetLabelPoint e T = U at nz xx ⊢
  cases U with
  | zero => exact (nz rfl).elim
  | some u v hv =>
    change ‖g u‖ ≤ 1 at xx
    change ‖g (2*v+E.a₁*u+E.a₃)‖ ≤ 1
    have eq : (2*v+E.a₁*u+E.a₃)^2 =
        (E.a₁*u+E.a₃)^2 + 4*(u^3+E.a₂*u^2+E.a₄*u+E.a₆) := by
      linear_combination 4 * ((E.toAffine.equation_iff ..).mp hv.1)
    apply le_of_sq_le_sq _ zero_le_one
    rw [← norm_pow,← map_pow,eq,one_pow]
    simp only [map_add,map_mul,map_pow,map_ofNat]
    exact add (pow (add (mul h1 xx) h3) _) (mul four
      (add (add (add (pow xx _) (mul h2 (pow xx _))) (mul h4 xx)) h6))
#print axioms jet_torsion_xyz
end Q484.Height
