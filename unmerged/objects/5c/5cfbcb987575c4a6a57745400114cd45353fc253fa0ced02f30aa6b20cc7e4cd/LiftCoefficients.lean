import Q484.CrystalFull.LiftField
import Q484.Crystal.TraceLinearEquiv

namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing

theorem lift_finite_residues {K I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I]
    (B : ValuationSubring K) (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (u : I → ResidueField B) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, ∃ a : integralPart B.toSubring F, residue B a.val = u i := by
  classical
  letI := Fintype.ofFinite I
  choose x hx using fun i => residue_surjective (u i)
  let s := Finset.univ.image (fun i => B.toSubring.subtype (x i))
  let M := IntermediateField.adjoin ℚ (↑s : Set K)
  have dim : FiniteDimensional ℚ M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro z _
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).isIntegral
  refine ⟨L ⊔ M,IntermediateField.finiteDimensional_sup _ _,le_sup_left,fun i => ?_⟩
  have mem : x i ∈ integralPart B.toSubring (L ⊔ M) := by
    change B.toSubring.subtype (x i) ∈ L ⊔ M
    apply (show M ≤ L ⊔ M from le_sup_right)
    apply IntermediateField.subset_adjoin
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact ⟨⟨x i,mem⟩,hx i⟩

def linear_marking_over {K : Type*} [Field K] [CharZero K]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (F : IntermediateField ℚ K)
    {D Y : WeierstrassCurve.Affine (ResidueField B)} [D.IsElliptic] [Y.IsElliptic]
    (e : D.Point ≃+ Y.Point) : Prop :=
  ∃ a b c d t : integralPart B.toSubring F, ∀ x : D.Point, x ≠ 0 →
    affineCoords Y (e x) false = residue B a.val * affineCoords D x false + residue B b.val ∧
    affineCoords Y (e x) true = residue B c.val * affineCoords D x true +
      residue B d.val * affineCoords D x false + residue B t.val

theorem descend_linear_markings {K I : Type*} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] [Finite I]
    (B : ValuationSubring K) [DecidableEq (ResidueField B)]
    (L : IntermediateField ℚ K) [FiniteDimensional ℚ L]
    (D Y : I → WeierstrassCurve.Affine (ResidueField B))
    [∀ i, (D i).IsElliptic] [∀ i, (Y i).IsElliptic]
    (e : ∀ i, (D i).Point ≃+ (Y i).Point) (he : ∀ i, traceLinearCoords (e i)) :
    ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ L ≤ F ∧
      ∀ i, linear_marking_over B F (e i) := by
  unfold traceLinearCoords at he
  choose a b c d t h using he
  let u (s : I × Fin 5) := ![a s.1,b s.1,c s.1,d s.1,t s.1] s.2
  obtain ⟨F,hF,hL,lift⟩ := lift_finite_residues B L u
  refine ⟨F,hF,hL,fun i => ?_⟩
  obtain ⟨a',ha⟩ := lift (i,0)
  obtain ⟨b',hb⟩ := lift (i,1)
  obtain ⟨c',hc⟩ := lift (i,2)
  obtain ⟨d',hd⟩ := lift (i,3)
  obtain ⟨t',ht⟩ := lift (i,4)
  refine ⟨a',b',c',d',t',fun x hx => ?_⟩
  rw [ha,hb,hc,hd,ht]
  exact h i x hx

end Q484.CrystalFull
