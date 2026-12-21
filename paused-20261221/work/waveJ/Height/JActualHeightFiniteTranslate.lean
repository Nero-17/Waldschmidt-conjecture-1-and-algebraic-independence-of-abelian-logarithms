import JActualHeightTranslatedCover
import JActualHeightSpecialChart
namespace Q484.CrystalFull
open Filter Q484.Crystal MvPolynomial IsLocalRing
set_option maxHeartbeats 4500000

theorem actualFiniteTranslate {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (D : WeierstrassCurve (ResidueField R)) [D.toAffine.IsElliptic]
    [Infinite D.toAffine.Point] (U : Bool × Bool → MvPolynomial Bool R)
    (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    {I : Type*} [Finite I] (x : I → D.toAffine.Point) :
    ∃ y : D.toAffine.Point, ∀ z ∈ insert y (Set.range fun i => x i + y),
      z ≠ 0 ∧ b z ≠ 0 ∧ ∀ j : Bool,
        eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 ∧
        ∀ t : Bool → R, affineCoords D.toAffine z = residue R ∘ t →
          IsUnit (eval t (U (true,j))) := by
  let good := fun z => onGraph D.toAffine (fun j => MvPolynomial.map (residue R) (U (false,j)))
    (fun j => MvPolynomial.map (residue R) (U (true,j))) z (b z)
  have h : ∀ᶠ z in cofinite, good z := gb
  have hall : ∀ᶠ y in cofinite, ∀ i, good (x i + y) := by
    apply Filter.eventually_all.mpr
    intro i
    change Set.Finite {y : D.toAffine.Point | ¬ good (x i+y)}
    have fin : Set.Finite {y : D.toAffine.Point | ¬ good y} := h
    exact fin.preimage ((show Set.InjOn (fun y => x i+y) Set.univ from
      fun _ _ _ _ he => add_left_cancel he).mono (Set.subset_univ _))
  obtain ⟨y,hy,hxy⟩ := (h.and hall).exists
  refine ⟨y,?_⟩
  intro z hz
  have hz' : good z := by
    rcases Set.mem_insert_iff.mp hz with rfl | ⟨i,rfl⟩
    · exact hy
    · exact hxy i
  refine ⟨hz'.1,hz'.2.2.1,?_⟩
  intro j
  have ne : eval (affineCoords D.toAffine z) (MvPolynomial.map (residue R) (U (true,j))) ≠ 0 :=
    hz'.2.1 j
  refine ⟨ne,?_⟩
  intro t ht
  rw [ht] at ne
  have natural (P : MvPolynomial Bool R) :
      eval (residue R ∘ t) (MvPolynomial.map (residue R) P) = residue R (eval t P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add P Q hp hq => simp only [map_add, hp, hq]
    | mul_X P i hp => simp [hp, Function.comp_apply]
  rw [natural] at ne
  exact (residue_ne_zero_iff_isUnit _).mp ne
end Q484.CrystalFull
