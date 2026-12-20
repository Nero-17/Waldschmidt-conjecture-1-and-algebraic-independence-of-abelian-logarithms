import Q484.Crystal.GraphEquality
import Q484.CrystalFull.LiftGraph
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Filter MvPolynomial

theorem entry75GraphExtension (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (f : AddMonoid.End W.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool ℂ)
    (rat : ∃ S, represents W S f)
    (inf : Set.Infinite {x | onGraph W.toAffine (fun j => T (false,j))
      (fun j => T (true,j)) x (f x)}) : represents W T f := by
  obtain ⟨S,hs⟩ := rat
  unfold represents at hs ⊢
  obtain ⟨z,hz⟩ := inf.nonempty
  have good : ∀ᶠ x in cofinite, x ∈ affineOpen W.toAffine ∧
      ∀ i, eval (affineCoords W.toAffine x) (T (true,i)) ≠ 0 :=
    affine_good_domain W.toAffine (fun j => T (true,j)) (fun i => ⟨z,hz.1,hz.2.1 i⟩)
  filter_upwards [hs,good] with x hx gx
  refine ⟨gx.1,gx.2,hx.2.2.1,fun i => ?_⟩
  rw [hx.2.2.2 i]
  apply (div_eq_div_iff (hx.2.1 i) (gx.2 i)).mpr
  by_contra ne
  let R := S (false,i) * T (true,i) - T (false,i) * S (true,i)
  have nz : eval (affineCoords W.toAffine x) R ≠ 0 := by
    simpa only [R,map_sub,map_mul,sub_ne_zero] using ne
  have away : ∀ᶠ y in cofinite, y ∈ affineOpen W.toAffine ∧
      ∀ _ : Bool, eval (affineCoords W.toAffine y) R ≠ 0 :=
    affine_good_domain W.toAffine (fun _ => R) (fun _ => ⟨x,gx.1,nz⟩)
  apply inf
  apply (eventually_cofinite.mp (hs.and away)).subset
  intro y h h'
  have e := (div_eq_div_iff (h'.1.2.1 i) (h.2.1 i)).mp
    ((h'.1.2.2.2 i).symm.trans (h.2.2.2 i))
  apply h'.2.2 false
  simp only [R,map_sub,map_mul,e,sub_self]

#print axioms entry75GraphExtension
end Q484.JointCrystal
