import Q484.HeightFull.HValueJetLong
namespace Q484.Height
open Q484.Crystal Q484.CrystalFull
open scoped PeriodPair
set_option maxHeartbeats 2000000
variable {k F : Type} [Field k] [DecidableEq k] [Field F] [DecidableEq F] [CharZero F]
    (D : WeierstrassCurve k) (E : WeierstrassCurve F) {N : ℕ}
    (e : killedBy N E.toAffine.Point ≃+ killedBy N D.toAffine.Point)

theorem jet_torsion_xyz_period [DecidableEq ℂ] (pos : 0 < N)
    (card : Nat.card {P : D.toAffine.Point // N • P = 0} = N^2)
    (j : F →+* ℂ) (L : PeriodPair)
    (π : ℂ →+ (E.map j).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ L.lattice)
    (coord : ∀ z ∉ L.lattice,
      ℘[L] z = affineCoords (E.map j).toAffine (π z) false + (E.map j).b₂/12 ∧
      ℘'[L] z = 2*affineCoords (E.map j).toAffine (π z) true +
        (E.map j).a₁*affineCoords (E.map j).toAffine (π z) false + (E.map j).a₃)
    (surj : Function.Surjective π) :
    ∃ (z : D.toAffine.Point → ℂ) (η : L.lattice.toAddSubgroup →+ ℂ)
      (t : D.toAffine.Point → ℂ) (b : D.toAffine.Point → F),
      (∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice) ∧
      (∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice) ∧
      (∀ P, N • P = 0 → P ≠ 0 →
        ℘[L] (z P) = j (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12) ∧
        ℘'[L] (z P) = j (2*affineCoords E.toAffine (jetLabelPoint e P) true +
          E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃)) ∧
      (∀ u ∉ L.lattice, ∀ w : L.lattice.toAddSubgroup,
        tracePeriodZeta L (u+w.val) = tracePeriodZeta L u + η w) ∧
      (∀ P, N • P = 0 → ∃ w : L.lattice.toAddSubgroup, w.val = N • z P ∧ (N:ℂ)*t P = η w) ∧
      (∀ P, N • P = 0 → P ≠ 0 → j (b P) = t P - tracePeriodZeta L (z P)) ∧
      JetModelSlopeLaw D E e b ∧
      ∀ (M : Type) [NormedField M] [IsUltrametricDist M] (p : ℕ)
        [Fact p.Prime] [NormedAlgebra ℚ_[p] M] (g : F →+* M), ¬ p ∣ N →
        ‖g E.a₁‖ ≤ 1 → ‖g E.a₂‖ ≤ 1 → ‖g E.a₃‖ ≤ 1 → ‖g E.a₄‖ ≤ 1 → ‖g E.a₆‖ ≤ 1 →
        ∀ T : D.toAffine.Point, N • T = 0 → T ≠ 0 →
        let x := affineCoords E.toAffine (jetLabelPoint e T) false
        let y := affineCoords E.toAffine (jetLabelPoint e T) true
        ‖g (x + E.b₂/12)‖ ≤ (p:ℝ)^2 ∧ ‖g (2*y+E.a₁*x+E.a₃)‖ ≤ 1 ∧ ‖g (b T)‖ ≤ (p:ℝ) := by
  letI : Algebra F ℂ := j.toAlgebra
  let r : E.toAffine.Point →+ (E.map j).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F ℂ)
  have inj : Function.Injective r :=
    WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine) (Algebra.ofId F ℂ)
  have xy (P : E.toAffine.Point) (hp : P ≠ 0) (a : Bool) :
      affineCoords (E.map j).toAffine (r P) a = j (affineCoords E.toAffine P a) := by
    cases P with
    | zero => exact (hp rfl).elim
    | some x y h => cases a <;> rfl
  choose z hz using fun P => surj (r (jetLabelPoint e P))
  have nz (P : D.toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) : jetLabelPoint e P ≠ 0 := by
    rw [jetLabelPoint_val e P hp]
    intro h
    have eq : e.symm ⟨P,hp⟩ = 0 := Subtype.ext h
    exact np (congrArg Subtype.val (e.symm.injective (eq.trans (map_zero e.symm).symm)))
  have mem (P : D.toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) : z P ∉ L.lattice := by
    intro h
    exact nz P hp np (inj ((hz P).symm.trans (((ker _).mpr h).trans (map_zero r).symm)))
  have add (P Q : D.toAffine.Point) (hp : N • P = 0) (hq : N • Q = 0) :
      z P + z Q - z (P+Q) ∈ L.lattice := by
    apply (ker _).mp
    rw [map_sub,map_add,hz,hz,hz,sub_eq_zero,← map_add]
    have hs : N • (P+Q) = 0 := by rw [nsmul_add,hp,hq,add_zero]
    rw [jetLabelPoint_val e _ hp,jetLabelPoint_val e _ hq,jetLabelPoint_val e _ hs]
    exact congrArg r (congrArg Subtype.val (map_add e.symm ⟨P,hp⟩ ⟨Q,hq⟩).symm)
  have coords (P : D.toAffine.Point) (hp : N • P = 0) (np : P ≠ 0) :
      ℘[L] (z P) = j (affineCoords E.toAffine (jetLabelPoint e P) false + E.b₂/12) ∧
      ℘'[L] (z P) = j (2*affineCoords E.toAffine (jetLabelPoint e P) true +
        E.a₁*affineCoords E.toAffine (jetLabelPoint e P) false + E.a₃) := by
    obtain ⟨hx,hy⟩ := coord (z P) (mem P hp np)
    rw [hz,xy _ (nz P hp np),WeierstrassCurve.map_b₂] at hx
    rw [hz,xy _ (nz P hp np),xy _ (nz P hp np)] at hy
    simp only [map_add,map_mul,map_div₀,map_ofNat]
    exact ⟨hx,hy⟩
  obtain ⟨η,t,b,quasi,ht,hb,law⟩ := jetModelSlopePeriod D E e pos card j L
    (trace_period_secant (E.map j).toAffine L π ker coord) z add mem coords
  refine ⟨z,η,t,b,add,mem,coords,quasi,ht,hb,law,?_⟩
  intro M _ _ p _ _ g h h1 h2 h3 h4 h6
  exact jet_torsion_xyz_long D E e b law p g pos h card h1 h2 h3 h4 h6
#print axioms jet_torsion_xyz_period
end Q484.Height
