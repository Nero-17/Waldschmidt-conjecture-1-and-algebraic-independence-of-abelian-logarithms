import Q484.MixedSlots.ThreeGridPlaceJointXYN7
import Q484.MixedSlots.ThreeGridPlaceMapN7
namespace Q484.ChartPhysical
open Q484.Crystal Q484.CrystalFull Q484.Height
open scoped PeriodPair
set_option maxHeartbeats 3200000
variable {F H K k : Type} [Field F] [Field H] [Field K] [CharZero K]
  [Field k] [DecidableEq k] [DecidableEq K] [DecidableEq H] [Algebra F H] [Algebra F K] {N : ℕ}
variable {C : Type} [Field C] [Algebra C F] [Algebra C H] [Algebra C K] [IsScalarTower C F H] [IsScalarTower C F K] (W : WeierstrassCurve C)
local notation "G₀" => WeierstrassCurve.Affine.Point (WeierstrassCurve.Affine.baseChange (WeierstrassCurve.toAffine W) H)
local notation "E₀" => (WeierstrassCurve.map W (algebraMap C K))

theorem threeGridPlaceTowerXYN7 (j : H →ₐ[C] K)
    (compat : ∀ x, j (algebraMap F H x) = algebraMap F K x)
    (a : G₀ → Bool → F)
    (ha : ∀ P, N • P = 0 → ∀ b, algebraMap F H (a P b) = affineCoords _ P b)
    (card : Nat.card {P : G₀ // N • P = 0} = N^2)
    (pos : 0 < N) (T : G₀) (ht : N • T = 0) (nt : T ≠ 0)
    (sep : ∀ P, N • P = 0 → P ≠ 0 → P ≠ T → P ≠ -T → a P false ≠ a T false)
    (φ : F →+* ℂ) (L : PeriodPair)
    (secant : ∀ u ∉ L.lattice, ∀ w ∉ L.lattice, ℘[L] u ≠ ℘[L] w →
      ℘[L] (u+w) = ((℘'[L] u-℘'[L] w)/(2*(℘[L] u-℘[L] w)))^2 - ℘[L] u - ℘[L] w)
    (z : G₀ → ℂ) (η : L.lattice.toAddSubgroup →+ ℂ)
    (shift : ∀ u ∉ L.lattice, ∀ v : L.lattice.toAddSubgroup,
      tracePeriodZeta L (u+v.val) = tracePeriodZeta L u + η v)
    (add : ∀ P Q, N • P = 0 → N • Q = 0 → z P + z Q - z (P+Q) ∈ L.lattice)
    (mem : ∀ P, N • P = 0 → P ≠ 0 → z P ∉ L.lattice)
    (coords : ∀ P, N • P = 0 → P ≠ 0 →
      ℘[L] (z P) = φ (a P false + (W.map (algebraMap C F)).b₂ / 12) ∧ ℘'[L] (z P) = φ (2*a P true + (W.map (algebraMap C F)).a₁*a P false + (W.map (algebraMap C F)).a₃))
    (v : L.lattice.toAddSubgroup) (hv : v.val = N • z T)
    (β : F) (read : φ β = η v / N - tracePeriodZeta L (z T))
    (D : WeierstrassCurve k)
    (e : killedBy N (E₀).toAffine.Point ≃+ killedBy N D.toAffine.Point)
    (B : D.toAffine.Point → K) (law : JetModelSlopeLaw D E₀ e B)
    :
    ∃ r : G₀ → D.toAffine.Point,
      (∀ P, N • P = 0 → ∀ b,
        algebraMap F K (a P b) = affineCoords (E₀).toAffine (jetLabelPoint e (r P)) b) ∧
      algebraMap F K β = B (r T) ∧
      (fun i => algebraMap F K ((![a T false + (W.map (algebraMap C F)).b₂/12,
        2*a T true + (W.map (algebraMap C F)).a₁*a T false + (W.map (algebraMap C F)).a₃,β] : Fin 3 → F) i)) =
        ![affineCoords (E₀).toAffine (jetLabelPoint e (r T)) false + (E₀).b₂/12,
          2*affineCoords (E₀).toAffine (jetLabelPoint e (r T)) true +
          (E₀).a₁*affineCoords (E₀).toAffine (jetLabelPoint e (r T)) false + (E₀).a₃, B (r T)] := by
  obtain ⟨g,inj,raw⟩ := threeGridPlaceMapN7 W.toAffine j (algebraMap F H)
    (algebraMap F K) compat N a ha
  obtain ⟨r,back,hβ,hxy⟩ := threeGridPlaceJointXYN7 card pos
    (fun P => a P false + (W.map (algebraMap C F)).b₂/12) (fun P => 2*a P true + (W.map (algebraMap C F)).a₁*a P false + (W.map (algebraMap C F)).a₃)
    T ht nt (fun P hp np ne nn he => sep P hp np ne nn (add_right_cancel he))
    φ L secant z η shift add mem coords v hv β read (algebraMap F K) D E₀ e B law
    g inj (W.map (algebraMap C F)) (by simp [WeierstrassCurve.map,IsScalarTower.algebraMap_apply C F K]) (fun P => a P false) (fun P => a P true)
    (fun _ _ _ => ⟨rfl,rfl⟩) (fun P hp _ => raw P hp)
  refine ⟨r,?_,hβ,?_⟩
  · intro P hp b
    rw [back P hp]
    cases b
    · exact (raw P hp).1
    · exact (raw P hp).2
  · rw [back T ht]
    exact hxy
#print axioms threeGridPlaceTowerXYN7
end Q484.ChartPhysical



