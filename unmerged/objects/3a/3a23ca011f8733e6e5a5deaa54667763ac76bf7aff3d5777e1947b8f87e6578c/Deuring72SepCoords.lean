import Q484.CrystalFull.Deuring72FieldCoords
import Q484.CrystalFull.Deuring72SepTorsion
import Q484.CrystalFull.Deuring72Pull
import Q484.Crystal.TraceGeometricLaws

namespace Q484.CrystalFull
open Q484.Crystal Filter MvPolynomial WeierstrassCurve.Affine
universe u

set_option maxHeartbeats 2200000 in
theorem deuring72_sep_coords {K L : Type u} [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] [IsSepClosed K] [IsAlgClosed L] [Infinite L]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p] (count : TraceTorsionCount.{u} p)
    (E : WeierstrassCurve K) [E.IsElliptic] (b : AddMonoid.End (E.map (algebraMap K L)).toAffine.Point)
    (hb : TraceRationalMap b) (i : Bool) :
    ∃ P Q : MvPolynomial Bool K, ∀ᶠ z in cofinite,
      eval (affineCoords (E.map (algebraMap K L)).toAffine z) (MvPolynomial.map (algebraMap K L) Q) ≠ 0 ∧
      eval (affineCoords _ z) (MvPolynomial.map (algebraMap K L) P) /
        eval (affineCoords _ z) (MvPolynomial.map (algebraMap K L) Q) = affineCoords _ (b z) i := by
  classical
  obtain ⟨P,Q,h⟩ := hb
  let V := (E.map (algebraMap K L)).toAffine
  obtain ⟨A⟩ := trace_atlas V
  let f := traceKernelPointHom E L
  have inj : Function.Injective f := Point.map_injective (W' := E.toAffine) (Algebra.ofId K L)
  let good := fun x : E.toAffine.Point => f x ∈ affineOpen V ∧
    eval (affineCoords V (f x)) (Q i) ≠ 0 ∧
    eval (affineCoords V (f x)) (P i) / eval (affineCoords V (f x)) (Q i) =
      affineCoords V (b (f x)) i
  have ha : ∀ᶠ x in cofinite, x ∈ affineOpen V := affineOpen_finite V
  have hg : ∀ᶠ x in cofinite, good x :=
    inj.tendsto_cofinite.eventually (ha.and (h.mono (fun _ hz => hz i)))
  let S := {x : E.toAffine.Point | (∃ n : ℕ, 0 < n ∧ ¬p ∣ n ∧ n • x = 0) ∧ good x}
  have hs : S.Infinite := by
    intro fin
    apply deuring72_sep_infinite p count E
    have he : ∀ᶠ x : E.toAffine.Point in cofinite,
        ¬ (∃ n : ℕ, 0 < n ∧ ¬p ∣ n ∧ n • x = 0) := by
      filter_upwards [hg,fin.eventually_cofinite_notMem] with x hx hn
      exact fun ht => hn ⟨ht,hx⟩
    have hf : {x : E.toAffine.Point | ¬ ¬ (∃ n : ℕ, 0 < n ∧ ¬p ∣ n ∧ n • x = 0)}.Finite := he
    simpa only [not_not] using hf
  letI : Infinite S := hs.to_subtype
  obtain ⟨R,T,ht⟩ := deuring72_field_coords A (fun t : S => f t.val)
    (fun _ _ eq => Subtype.ext (inj eq)) (fun t => t.property.2.1)
    (fun t => affineCoords E.toAffine t.val) (fun t => funext (deuring72_point_coords E L t.val))
    (P i) (Q i) (fun t => t.property.2.2.1) (by
      intro t
      obtain ⟨y,hy⟩ := deuring72_sep_end p count E L b t.val t.property.1
      have ey : f y = b (f t.val) := by
        dsimp only [f]
        rw [traceKernelPointHom_apply, traceKernelPointHom_apply]
        exact hy
      refine ⟨affineCoords E.toAffine y i, (div_eq_iff t.property.2.2.1).mp ?_⟩
      exact t.property.2.2.2.trans (by rw [← ey]; exact deuring72_point_coords E L y i))
  refine ⟨R,T,?_⟩
  filter_upwards [ht,h] with z hz he
  exact ⟨hz.1,hz.2.symm.trans (he i).2⟩

#print axioms deuring72_sep_coords
end Q484.CrystalFull

