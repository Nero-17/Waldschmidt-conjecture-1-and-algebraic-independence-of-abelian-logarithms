import Q484Recovery046
import JActualHeightFiniteTranslate
namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing
set_option maxHeartbeats 4800000

private theorem recovery052Cover {k : Type*} [Field k] (D : WeierstrassCurve.Affine k) [D.IsElliptic] :
    (PrimeSpectrum.basicOpen (pdFx D) : Set (PrimeSpectrum D.CoordinateRing)) ∪
      (PrimeSpectrum.basicOpen (pdFy D) : Set (PrimeSpectrum D.CoordinateRing)) = Set.univ := by
  refine Set.eq_univ_of_forall fun P => ?_
  change pdFx D ∉ P.asIdeal ∨ pdFy D ∉ P.asIdeal
  by_cases hx : pdFx D ∈ P.asIdeal
  · right
    intro hy
    obtain ⟨u,v,h⟩ := pdPartialsCoprime D
    have h1 := P.asIdeal.add_mem (P.asIdeal.mul_mem_left u hx) (P.asIdeal.mul_mem_left v hy)
    rw [h] at h1
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr h1)
  · exact Or.inl hx

theorem recovery052 {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (x : I → D.toAffine.Point) :
    let good := fun z : D.toAffine.Point => z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
      eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
      ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
        IsUnit (eval t (U (true,j)))
    ∃ y w : D.toAffine.Point, good y ∧ good w ∧ (∀ i, good (x i + w)) ∧
      (∀ z, good (z+y) ∨ good (z+w)) ∧
      (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
        (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ := by
  intro good
  have unit (z : D.toAffine.Point) (j : Bool)
      (ne : eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0)
      (t : Bool → R) (ht : affineCoords D.toAffine z = residue R ∘ t) :
      IsUnit (eval t (U (true,j))) := by
    rw [ht, MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp] at ne
    exact (residue_ne_zero_iff_isUnit _).mp ne
  obtain ⟨y,hy⟩ := actualTranslatedCover (residue R) D U b gb 0
  obtain ⟨ny,by',dy⟩ := hy y (Set.mem_insert _ _)
  have gy : good y := ⟨ny,by',fun j => ⟨(dy j).1, unit y j (dy j).1⟩⟩
  have hg : ∀ᶠ z in cofinite, good z := by
    have graph : ∀ᶠ z in cofinite, onGraph D.toAffine (fun j => MvPolynomial.map (residue R) (U (false,j)))
      (fun j => MvPolynomial.map (residue R) (U (true,j))) z (b z) := gb
    apply graph.mono
    intro z hz
    exact ⟨hz.1,hz.2.2.1,fun j => ⟨hz.2.1 j, unit z j (hz.2.1 j)⟩⟩
  let bad := {z : D.toAffine.Point | ¬ good (z+y)}
  have hb : bad.Finite := by
    have fin : Set.Finite {z : D.toAffine.Point | ¬ good z} := hg
    exact fin.preimage ((show Set.InjOn (fun z => z+y) Set.univ from
      fun _ _ _ _ he => add_right_cancel he).mono (Set.subset_univ _))
  letI : Fintype ↥bad := hb.fintype
  let marks : I ⊕ ↥bad → D.toAffine.Point := Sum.elim x Subtype.val
  obtain ⟨w,hw⟩ := actualFiniteTranslate D U b gb marks
  have allMarks (i) : good (marks i + w) :=
    hw (marks i + w) (Set.mem_insert_of_mem _ ⟨i,rfl⟩)
  refine ⟨y,w,gy,hw w (Set.mem_insert _ _),fun i => allMarks (.inl i),?_,recovery052Cover D.toAffine⟩
  intro z
  by_cases h : good (z+y)
  · exact Or.inl h
  · exact Or.inr (allMarks (.inr ⟨z,h⟩))

#print axioms recovery052
end Q484.CrystalFull
