import Q484.SignedFull.DirectPsiTowerMoveB
import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainVectorSection
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)

open Q484.Height.SigmaPeriods
set_option synthInstance.maxSize 8192
open Q484.HeightDisk Q484.Crystal PowerSeries
variable {L : Type} [NontriviallyNormedField L] [CharZero L] [IsUltrametricDist L] [CompleteSpace L]
    (σ : F →+* L) (E : WeierstrassCurve L) [E.IsElliptic]
    (P : M.A.pointsOver F →+ E.toAffine.Point)
    (hg : σ (algebraMap K F g₂) = E.c₄/12)
    (hx : ∀ a, a ≠ 0 → σ (markedX (φ a)) = affineCoords E.toAffine (P a) false + E.b₂/12)
    (hy : ∀ a, a ≠ 0 → σ (markedY (φ a)) = 2*affineCoords E.toAffine (P a) true +
      E.a₁*affineCoords E.toAffine (P a) false + E.a₃)
include D inj compat deg τ hg hx hy in
theorem towerMoveBAdd :
    ∀ a c : M.E.ambientPoints F, P (M.E.project _ a) ≠ 0 → P (M.E.project _ c) ≠ 0 →
      P (M.E.project _ a) + P (M.E.project _ c) ≠ 0 →
      σ (M.value (a+c)) = σ (M.value a) + σ (M.value c) -
        (longAffineSlope E (P (M.E.project _ a)) (P (M.E.project _ c)) + E.a₁/2) := by
  intro a c ha hc hs
  let A := M.archEmbed D g₃ φ inj compat deg τ
  choose lg law using fun b : M.A.pointsOver F =>
    D.onto (restrictPoints M.A.variety (changeArrow τ) b)
  have xy := markedArchAffineXY (A:=M.A) M.e g₂ g₃ φ inj compat τ D.projC D.X D.Y D.chart
  let d : MarkedArchSigmaData τ.toRingHom (algebraMap K F g₂)
      (fun b => markedX (φ b)) (fun b => markedY (φ b)) D.S lg := {
    C := M.A.pointsOver ℂ
    A := D.U₀
    X := D.X
    Y := D.Y
    ζ := D.ζ
    disc := D.disc
    emb := restrictPoints M.A.variety (changeArrow τ)
    proj := D.projC
    Λ := D.Λ
    quasi := D.quasi
    periods := D.h
    exactness := D.exactness
    law := law
    nz := fun a z he hn hz => ((map_ne_zero_iff _ A.inj).mpr hn)
      (he.symm.trans ((D.hz z).mp hz))
    hp := fun a z he hn => (xy a z he hn).1
    hy := fun a z he hn => (xy a z he hn).2
    ode := by
      intro v hv
      rw [show τ.toRingHom (algebraMap K F g₂) = algebraMap K ℂ g₂ from τ.commutes g₂]
      exact D.ode v hv }
  have hi : Function.Injective (vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c)) := by
    intro x y he
    have ne : M.E.project _ a ≠ 0 := fun h => ha (by rw [h,map_zero])
    have nn : D.projC (lg (M.E.project _ a)) ≠ 0 := by
      rw [law]; exact (map_ne_zero_iff _ A.inj).mpr ne
    have h := (D.ch _ x nn).trans ((congrArg (_ + ·) he).trans (D.ch _ y nn).symm)
    have hz := (map_sub D.expV _ _).trans (sub_eq_zero.mpr h)
    simp only [Prod.mk_sub_mk,sub_self,add_sub_add_right_eq_sub] at hz
    exact sub_eq_zero.mp (D.vertical _ hz)
  exact rankArchVectorAdd d (M.E.project _) M.value D.expV _ hi
    (vectorLocalAtZero M.E M.e M.s) (restrictPoints M.E.total (changeArrow τ)) D.ch
    (fun x hn => (A.readV x hn).symm) σ E P hg hx hy a c ha hc hs
open Q484.Signed.Direct
include D inj compat deg τ hg hx hy in
theorem towerMoveB {N : ℕ} [NeZero N] (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (hi : Function.Injective P) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (W Z : PowerSeries L)
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (PowerSeries.X*Z) = PowerSeries.subst (PowerSeries.X*Z) (longField E W))
    (H : AddSubgroup E.toAffine.Point) (e : parameterDisk p L ≃+ H)
    (he : ∀ q : parameterDisk p L, (e q).val = longGroupPoint E W Z q.val)
    (T : M.A.pointsOver F) (Y R : M.E.ambientPoints F) (n t : ℕ)
    (kill : N • T = 0) (div : N • Y = t • (n • R))
    (z v : L) (shift : Fin 2 → L)
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hu : ‖shift 0‖ ≤ ((p:ℝ)^6)⁻¹)
    (hs : shift 0 = (n:L)*((t:L)/N)*z) (hv : shift 1 = (n:L)*((t:L)/N)*v)
    (move : P (M.E.project _ Y) = P T + longGroupPoint E W Z (shift 0))
    (hr : P (M.E.project _ R) = longGroupPoint E W Z z)
    (base : σ (M.value R) = v - longL E W Z z)
    (nz : z ≠ 0) (nt : P T ≠ 0) (ny : P (M.E.project _ Y) ≠ 0) :
    σ (M.value Y) = σ (M.value (M.pure β T)) + shift 1 - longL E W Z (shift 0) -
      longDiskSlope E (P T) (longGroupPoint E W Z (shift 0)) := by
  obtain ⟨h0,hl⟩ := longDiskZeta E W Z hw hflow H e he
    (zetaLaw p E W Z h1 h2 h3 h4 h6 hw hflow)
  have ht : M.E.project _ (M.pure β T) = T ∧ N • M.pure β T = 0 := by
    unfold pure
    rw [dif_pos kill]
    exact manyNodeVectorPure M.E M.e β ⟨T,kill⟩
  rw [← mul_smul] at div
  by_cases hm : t*n = 0
  · have ht' : (n:L)*((t:L)/N) = 0 := by
      rcases Nat.mul_eq_zero.mp hm with h|h <;> simp [h]
    rw [hm,zero_smul] at div
    rw [ht',zero_mul] at hs hv
    rw [hs,longGroupPoint_zero,add_zero] at move
    rw [M.pure_eq β T Y (hi move) div,hv,hs,h0,longGroupPoint_zero,longDiskSlope,
      if_pos (Or.inr (Or.inl rfl)),add_zero,sub_zero,sub_zero]
  let q : parameterDisk p L := ⟨shift 0,hu⟩
  let r : parameterDisk p L := ⟨z,hz⟩
  have add := M.towerMoveBAdd D g₃ φ inj compat deg τ σ E P hg hx hy
  have eq := moveBPositive E W Z H e (P.comp (M.E.project _ : M.E.ambientPoints F →+ M.A.pointsOver F)) (σ ∘ M.value) add hl
    (M.pure β T) Y R (t*n) hm ht.2 div q r
    (by simp only [AddMonoidHom.comp_apply,ht.1,he]; exact move)
    (by rw [he]; exact hr) nz (by rw [AddMonoidHom.comp_apply,ht.1]; exact nt) ny
  simp only [Function.comp_apply,AddMonoidHom.comp_apply,ht.1,he,q,r,base,sub_add_cancel,
    Nat.cast_mul] at eq
  rw [eq,hv]
  ring
#print axioms towerMoveB
end
end Q484.JointCrystal.ManyNodeVectorModel


