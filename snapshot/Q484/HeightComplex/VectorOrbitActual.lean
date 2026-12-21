import Q484.HeightComplex.VectorChartTorsion
import Q484.HeightFull.GridOrbitVector

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Crystal Q484.Mixed ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F I T : Type} [Field L] [Field F] [Algebra L F] [CharZero F] [AddCommGroup T]
  {A : AbelianVariety L} (E : VectorExtension A) {N n : ℕ}
  {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]
local notation "Src" => schemePoints G (Over.mk (fieldSpecMap L F))
local notation "Tgt" => schemePoints B (Over.mk (fieldSpecMap L F))
local notation "Idx" => I ⊕ (Bool × Fin 2)
local notation "Grid" => Multiplicative (Fin n → ZMod N)
variable (f : I → (G ⟶ E.total)) [∀ i, IsMonHom (f i)]
  (p : B ⟶ A.variety) [IsMonHom p]
  (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
  (s : ∀ i, standardObject A e i ⟶ E.total)
  (φ : E.ambientPoints F →+ T)

def gridVectorHom (i : I) : Src →+ T := φ.comp (mapFieldPoints (f i))

def gridPureHom (N : ℕ) (y : Tgt) : T := φ (chartLift E e s N (mapFieldPoints p y))

theorem gridPureHom_torsion (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hN : N ≠ 0) (y : Tgt) (hy : N • y = 0) :
    N • gridPureHom E p e s φ N y = 0 := by
  rw [gridPureHom, ← map_nsmul, chartLift_torsion E e s hs hN _ (by
    rw [← map_nsmul,hy,map_zero]),map_zero]

theorem chartVectorLifts_apply (N : ℕ) (z : Src) (Y : Bool → Fin 2 → Tgt) (i : Idx) :
    φ (chartVectorLifts E f p e s N z Y i) =
      combined (fun j => gridVectorHom E f φ j z) (fun a j => gridPureHom E p e s φ N (Y a j)) i := by
  cases i <;> rfl

theorem gridOrbitVector_actual [LinearOrder I] [NeZero N]
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (q : Src) (basis : killedBy N Src ≃+ TorsionCoords I N)
    (β : killedBy N Tgt ≃+ ZMod N × ZMod N)
    (idx : Col I (PairIndex I) ≃ Fin n) (a : Src) (hq : N • q = a) :
    let rows := hpOrbitInput q basis β idx.symm
    let Y : Idx → T := Sum.elim (fun i => gridVectorHom E f φ i q) (fun _ => 0)
    (∀ i, N • Y (.inl i) = gridVectorHom E f φ i a) ∧
    ∃ tors : Grid → Idx → T, (∀ y i, N • tors y i = 0) ∧
      ∀ y i, φ (chartVectorLifts E f p e s N (rows y).2.1 (rows y).2.2 i) =
        gridPeriodCount I (columnSplit I N (y.toAdd ∘ idx)).1.1.val i • Y i + tors y i := by
  intro rows Y
  obtain ⟨hy,tors,ht,hz⟩ := gridOrbitVector q basis β idx (gridVectorHom E f φ)
    (gridPureHom E p e s φ N) (gridPureHom_torsion E p e s φ hs (NeZero.ne N)) a hq
  exact ⟨hy,tors,ht,fun y i => (chartVectorLifts_apply E f p e s φ N _ _ i).trans (hz y i)⟩

#print axioms gridPureHom_torsion
#print axioms gridOrbitVector_actual
end
end Q484.Height.MarkedProjectionData
