import Q484.HeightComplex.FactorModeColumns
import Q484.JointCrystal.ActualColumnPool
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.HeightComplex.MarkedFixedProjection
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W W₀ : WeierstrassCurve.Affine K)
  (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] [GrpObj B₀] [IsCommMonObj B₀]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => d₁.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

open CategoryTheory.Limits Q484.HeightFull
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
theorem windowBettiProjection
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b)
    (t : ℕ)
    (base : I → schemePoints G (Over.mk (fieldSpecMap K (M t))) →+
      schemePoints B (Over.mk (fieldSpecMap K (M t))))
    (hb : ∀ z j, π (towerPoints K (M t) L G z) j = b₁ (towerPoints K (M t) L B (base j z)))
    (z : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t))))) (j : I) :
    base j z.val = ((β t).symm ((b t z).1 j)).val := by
  have he : β t (torsionProjection (N t) (base j) z) = (b t z).1 j := by
    rw [matchB.2.1,matchB.2.2.1]
    apply congrArg (d₁.basis (N t) (NeZero.ne _))
    apply Subtype.ext
    exact (hb z.val j).symm
  rw [← he, AddEquiv.symm_apply_apply]
  rfl

theorem windowBettiDecode
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b)
    (t : ℕ)
    (base : I → schemePoints G (Over.mk (fieldSpecMap K (M t))) →+
      schemePoints B (Over.mk (fieldSpecMap K (M t))))
    (hb : ∀ z j, π (towerPoints K (M t) L G z) j = b₁ (towerPoints K (M t) L B (base j z)))
    (P Q : schemePoints G (Over.mk (fieldSpecMap K (M t)))) (hQ : N t • Q = P)
    {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I)) (x : Fin d → ZMod (N t)) (j : I) :
    base j (curveModelMarked (N t) P (curveModelDecode (N t) P Q hQ (b t) (β₀ t) (β t) (x ∘ idx.symm)).1) =
      curveBoxMarkedPoint (β t) (fun r => base r Q) j (x (idx.symm .scalar)) (curveBoxPair idx (.inl j) x) := by
  exact curveBoxDecode_marked P Q hQ idx (b t) (β₀ t) (β t) base
    (windowBettiProjection W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b matchB t base hb) x j

open Q484.Height.ComplexFactor
theorem windowBettiFixed
    (F : Type) [Field F] [Algebra K F]
    (u : G ⟶ (∏ᶜ fun _ : I => B)) [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)]
    (p : I → schemePoints B (Over.mk (𝟙 (Spec (.of K))))) :
    let base := fun z k => mapFieldPoints (L := F) (u ≫ Pi.π (fun _ : I => B) k) z
    let mark := fun (j : I) (l : upperMarks j) => restrictPoints B (fieldPointArrow K F) (p l.val)
    (∀ (g : F ≃ₐ[K] F) z j, g • base z j = base (g • z) j) ∧
      (∀ (g : F ≃ₐ[K] F) j l, g • mark j l = mark j l) := by
  exact ⟨fun g z j => (mapFieldPoints_smul (u ≫ Pi.π (fun _ : I => B) j) g z).symm,
    fun g _ l => smul_extendPoints g (p l.val)⟩

theorem windowBettiBase
    (F : Type) [Field F] [Algebra K F] [Algebra F L] [IsScalarTower K F L]
    {H : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, H j ⟶ B)
    (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
    (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow f))
    [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (f j)]
    [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L)) :
    let π := fun j => b₁.toAddMonoidHom.comp (mapFieldPoints (L := L) (f j))
    let φ := (schemeFibreEquiv (L := L) f u v sq).trans
      (fibreChange b₁ (fun j => mapFieldPoints (L := L) (f j)))
    ∀ z j, realizedProjection π φ (towerPoints K F L G z) j =
      b₁ (towerPoints K F L B (mapFieldPoints (u ≫ Pi.π (fun _ : I => B) j) z)) := by
  exact markedFixedProjection F f u v sq b₁
    (AddMonoidHom.pi fun j => mapFieldPoints (u ≫ Pi.π (fun _ : I => B) j)) (fun _ _ => rfl)

theorem windowBettiTorusDiff
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b)
    (t : ℕ)
    (hi : Function.Injective i) (hex : ∀ y, π y = 0 ↔ ∃ z, i z = y)
    (z y : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))))
    (h : (b t z).1 = (b t y).1) :
    let root := coordinateKilledBy (N t) (PairIndex I) (canonicalBettiRoot L (N t) (NeZero.ne _))
    towerPoints K (M t) L G z.val = towerPoints K (M t) L G y.val +
      i (root.symm ((b t z).2 - (b t y).2)).val := by
  intro root
  let u := torsionProjection (N t) (towerPoints K (M t) L G) (z-y)
  have hu : torsionProjection (N t) π u = 0 := by
    apply (coordinateKilledBy (N t) I (d₁.basis (N t) (NeZero.ne _))).injective
    rw [map_zero]
    change coordinateKilledBy _ _ _ (torsionProjection _ _ (torsionProjection _ _ (z-y))) = _
    rw [← matchB.2.2.1, map_sub, Prod.fst_sub, h, sub_self]
  obtain ⟨w,hw⟩ := (hex u.val).mp (congrArg Subtype.val hu)
  have hw' : N t • w = 0 := by
    apply hi
    rw [map_nsmul,hw,map_zero]
    exact u.property
  have he := matchB.2.2.2 t (z-y) ⟨w,hw'⟩ (Subtype.ext hw.symm)
  rw [map_sub, Prod.snd_sub] at he
  rw [he,show root.symm (root ⟨w,hw'⟩) = _ from root.symm_apply_apply ⟨w,hw'⟩]
  change _ = _ + i w
  rw [hw]
  change _ = _ + towerPoints K (M t) L G (z.val-y.val)
  rw [map_sub,add_comm,sub_add_cancel]

#print axioms windowBettiTorusDiff
#print axioms windowBettiFixed
#print axioms windowBettiBase
#print axioms windowBettiDecode
end Q484.JointCrystal
