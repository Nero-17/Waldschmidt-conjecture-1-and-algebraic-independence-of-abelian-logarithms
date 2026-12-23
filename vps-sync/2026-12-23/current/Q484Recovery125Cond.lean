import JActual39ChangeFamily
import JActual39GanzOutput
namespace Q484.Main
open Q484.Rank Q484.Spectral Q484.Tensor Q484.OneEquation
open CategoryTheory Q484.Geometry Q484.Spread Module
open scoped Classical CategoryTheory.MonObj CategoryTheory.Obj

private theorem select125 {n m s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ)
    {V : Submodule ℚ (Fin n × Fin m → ℚ)}
    (h : Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V) :
    ∃ (t : ℕ) (j : Fin t ↪ Fin s) (q : Basis (Fin t) ℚ V),
      ∀ i, ganzFamily q i = M (j i) := by
  classical
  let f := fun i (z : Fin n × Fin m) => M i z.1 z.2
  obtain ⟨S,sub,sp,li⟩ := exists_linearIndependent ℚ (Set.range f)
  letI := (Set.finite_range f).subset sub |>.fintype
  let e := (Fintype.equivFin S).symm
  let g := fun i => (e i).val
  have hg : LinearIndependent ℚ g := li.comp e e.injective
  have rg : Set.range g = S := by
    ext y
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hy
      obtain ⟨i,hi⟩ := e.surjective ⟨y,hy⟩
      exact ⟨i,congrArg Subtype.val hi⟩
  have eq : Submodule.span ℚ (Set.range g) = V := by rw [rg,sp]; exact h
  have lift : ∀ i, ∃ j, f j = g i := fun i => sub (e i).property
  choose j hj using lift
  have inj : Function.Injective j := by
    intro i k hik
    exact hg.injective (by rw [← hj i, ← hj k, hik])
  clear h
  subst V
  refine ⟨_,⟨j,inj⟩,Basis.span hg,?_⟩
  intro i
  ext u v
  change (Basis.span hg i).val (u,v) = f (j i) (u,v)
  rw [Basis.coe_span_apply, hj]

set_option maxHeartbeats 2400000 in
theorem actual39_recovery125 (refs : ClassicalReferences) (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {n m : ℕ} (A : AbelianVariety ℚ) (b : Basis (Fin n) ℚ (lieSpace A.variety A.origin))
    (x : Fin m → A.points) :
    let B := baseChangeAbelian (AlgebraicClosure ℚ) A
    ∃ (F : FamilyGeometry B (geometricTuple A x)) (D : B.parameters (Fin n)),
      B.goodParameters D ∧ rationalBasisChart (AlgebraicClosure ℚ) A b D ∧
      let V := rationalPart (Submodule.span (AlgebraicClosure ℚ) (Set.range (F.columns D)))
      ∀ {s : ℕ} (M : Fin s → Matrix (Fin n) (Fin m) ℚ),
        Submodule.span ℚ (Set.range fun i (z : Fin n × Fin m) => M i z.1 z.2) = V →
        ∃ (t : ℕ) (j : Fin t ↪ Fin s) (q : Basis (Fin t) ℚ V),
          (∀ i, ganzFamily q i = M (j i)) ∧
          (∃ C : Matrix (Fin t) (Fin s) ℚ, ∀ k u v, M k u v = ∑ i, C i k * ganzFamily q i u v) ∧
          (∃ B' : Matrix (Fin s) (Fin t) ℚ, ∀ i u v, ganzFamily q i u v = ∑ k, B' k i * M k u v) ∧
          actual39_generic_rank M = actual39_generic_rank (ganzFamily q) ∧
          (V = ⊥ → t = 0 ∧ actual39_generic_rank M = 0) ∧
          ∀ (p : ℕ) [Fact p.Prime], basisDimension A b p ∧
            structuralRank ℚ (basisLogMatrix A b p x) = actual39_generic_rank (ganzFamily q) ∧
            (basisLogMatrix A b p x).rank = actual39_generic_rank (ganzFamily q) := by
  intro B
  obtain ⟨F,D,hD,hb,out⟩ := actual39_ganz_output refs flux seed A b x
  refine ⟨F,D,hD,hb,?_⟩
  intro V s M hM
  obtain ⟨t,j,q,sel⟩ := select125 M hM
  obtain ⟨forward,back⟩ := (actual39_compare_family q M).mp hM
  obtain ⟨_,_,_,_,rankM,allp⟩ := out M hM
  have eq := rankM.trans (actual39_ganz_basis q).symm
  refine ⟨t,j,q,sel,forward,back,eq,?_,?_⟩
  · intro hz
    have ht : t = 0 := by
      have dim := Module.finrank_eq_card_basis q
      rw [Fintype.card_fin] at dim
      exact dim.symm.trans (by rw [hz]; simp)
    refine ⟨ht,eq.trans ?_⟩
    subst t
    exact actual39_ganz_zero _
  · intro p hp
    rw [← eq]
    exact allp p
end Q484.Main
