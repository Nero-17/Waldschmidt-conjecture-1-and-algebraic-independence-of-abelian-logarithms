import Q484.Crystal.RealVeluSpecKernelSum23
import Q484.Crystal.RealVeluSumReduce23
import Q484.Crystal.RealVeluIntegral23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluSpecIntegral23 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (count : TraceTorsionCount.{0} 3)
    {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L] [DecidableEq L]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (r : Point (E.baseChange L) →+ (spec z).toAffine.Point)
    {B : Type} [CommRing B] (ι : B →+* L) (inj : Function.Injective ι) (red : B →+* k)
    (hr : TracePointResidue ι red (E.baseChange L) (spec z) r)
    (H : Fin 4 → AddSubgroup (Point (E.baseChange L)))
    [∀ j, Fintype (H j)] [∀ j, DecidableEq (H j)]
    (good : ∃ e : killedBy 4900 (Point (E.baseChange L)) ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = r x.val)
    (ground : ∀ P : Point (E.baseChange L), (4900 : ℕ) • P = 0 →
      ∀ b, ∃ y : F, algebraMap F L y = affineCoords _ P b) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ)
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    (∀ j x, x ∈ H j ↔ (4900 : ℕ) • x = 0 ∧ β j (src (r x)) = 0) →
    (∀ j, ∀ P ∈ H j, (4900 : ℕ) • P = 0) ∧
    ∃ S : Fin 4 → F, ∀ j,
      (∑ x ∈ Finset.univ.erase (0 : H j), affineCoords (E.baseChange L) x.val false) =
        algebraMap F L (S j) ∧
      ∃ f : H j ≃+ ((β j).comp src.toAddMonoidHom).ker,
        (∀ x, (f x).val = r x.val) ∧
        letI : Fintype ((β j).comp src.toAddMonoidHom).ker := Fintype.ofEquiv (H j) f.toEquiv
        ∃ s : B, ι s = algebraMap F L (S j) ∧
          (∀ t : B, ι t = algebraMap F L (S j) → t = s) ∧
          red s = (∑ x ∈ Finset.univ.erase (0 : H j),
            affineCoords (spec z).toAffine (r x.val) false) ∧
          red s = (∑ y ∈ Finset.univ.erase (0 : ((β j).comp src.toAddMonoidHom).ker),
            affineCoords (spec z).toAffine y.val false) := by
  intro ζ J β src hH
  letI : (E.baseChange L).IsElliptic := by
    change (E.map (algebraMap F L)).IsElliptic
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact E.isUnit_Δ.map _⟩
  obtain ⟨torsion,S,sums⟩ :=
    firstDeuringRealVeluSpecKernelSum23 U hu a ha spec ss z count E r H good ground hH
  refine ⟨torsion,S,?_⟩
  intro j
  obtain ⟨sum,f,hf,matchSum⟩ := sums j
  letI : Fintype ((β j).comp src.toAddMonoidHom).ker := Fintype.ofEquiv (H j) f.toEquiv
  obtain ⟨s,hs,rs,uniq⟩ := firstDeuringRealVeluSumReduce23 ι inj red (spec z) r (H j)
    (fun x => affineCoords (E.baseChange L) x.val false) (S j) sum
    (fun x hx => firstDeuringRealVeluIntegral23 ι red (E.baseChange L) (spec z) r hr good
      x.val (torsion j x.val x.property) (fun h => hx (Subtype.ext h)))
  exact ⟨sum,f,hf,s,hs,uniq,rs,rs.trans matchSum⟩

#print axioms firstDeuringRealVeluSpecIntegral23
end Q484.Crystal.NeroFirstCopy
