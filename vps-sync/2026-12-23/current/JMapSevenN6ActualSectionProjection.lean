import JMapSevenN6ProjectionSectionFrames
import JMapSevenN6GlobalSectionDeltaExpansion

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart Veronese N6Power
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096

private theorem n6ActualQuotientEq {X : Scheme.{0}} (L : X.Modules)
    (h k : Γ(L,⊤)) (eq : h = k) (M : ℕ) (W : X.Opens)
    (hh : W ≤ n6SectionStalkOpen L h) (hk : W ≤ n6SectionStalkOpen L k)
    (v : Γ(tensorPower L M,W)) :
    n6SectionQuotient L h M W hh v = n6SectionQuotient L k M W hk v := by
  subst k
  rfl

theorem n6ActualSectionProjection {K I : Type} [Field K] [CharZero K] [Fintype I] (g : ℕ)
    (X₀ : Over (Spec (.of K))) [TopologicalSpace.NoetherianSpace X₀.left]
    [IrreducibleSpace X₀.left] [AlgebraicGeometry.IsReduced X₀.left]
    (proper : IsProper X₀.hom) (dim : topologicalKrullDim X₀.left = g)
    (L : X₀.left.Modules) (t : I → Γ(L,⊤))
    (gen : ∀ x : X₀.left, ∃ W : X₀.left.Opens, x ∈ W ∧ ∃ h : Γ(L,⊤),
      W ≤ n6SectionStalkOpen L h ∧ n6SectionValue L h W ∈
        Submodule.span Γ(X₀.left,W) (Set.range (fun j => n6SectionValue L (t j) W)))
    (aff : ∀ j, IsAffineOpen (n6SectionStalkOpen L (t j)))
    (surj : ∀ j, n6SectionAevalSurjective X₀
      (n6SectionStalkOpen L (t j)) (n6SectionRatio L t j))
    (i : I) (hi : t i ≠ 0) :
    letI : IsIntegral X₀.left := isIntegral_of_irreducibleSpace_of_isReduced _
    ∃ π : X₀.left ⟶ space (Option (Fin g)) K,
      let j : Option (Fin g) := none
      let W := π ⁻¹ᵁ U K j
      let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
      π ≫ projection _ K = X₀.hom ∧ IsFinite π ∧ IsDominant π ∧
      IsAffineOpen W ∧ Dense (W : Set X₀.left) ∧
      ∃ (hw : W = n6SectionStalkOpen L (t i)) (hn : Nonempty W),
      letI := hn
      letI := q.toAlgebra
      ∃ (_ : FaithfulSMul (poly K j) Γ(X₀.left,W)) (_ : Module.Finite (poly K j) Γ(X₀.left,W))
        (m : ℕ) (b : Module.Basis (Fin m) (frac K j) (FractionRing Γ(X₀.left,W)))
        (w : Fin m → Γ(X₀.left,W)) (A : Matrix (Fin m) (Fin m) (poly K j))
        (δ : Γ(X₀.left,W)) (a c : ℕ),
        (∀ l, algebraMap Γ(X₀.left,W) (FractionRing Γ(X₀.left,W)) (w l) = b l) ∧
        A.det ≠ 0 ∧ (toFrac K j).mapMatrix A = Algebra.traceMatrix (frac K j) b ∧
        q A.det = δ ∧ δ ≠ 0 ∧ (∀ l k, (A l k).totalDegree ≤ 2*a) ∧
        let D := X₀.left.basicOpen δ
        let ρ := (X₀.left.presheaf.map (homOfLE (X₀.left.basicOpen_le δ)).op).hom
        (∀ r : K, ρ (q (MvPolynomial.C r)) = algebraMap K Γ(X₀.left,D) r) ∧
        ∃ u : Γ(X₀.left,D), ρ δ * u = 1 ∧
          let G := Sum.elim (fun k => ρ (q (MvPolynomial.X k)))
            (Sum.elim (fun l => ρ (w l)) (fun _ : Unit => u))
          ∀ (M : ℕ) (s : Γ(tensorPower L M,⊤)),
            let x := n6SectionQuotient L (t i) M W hw.le
              (n6SectionValue (tensorPower L M) s W)
            ∃ C : Fin m → poly K j,
              (∑ l, q (C l) * w l) = δ * x ∧
              MvPolynomial.aeval G (n6DeltaPolynomial C 0) = ρ x ∧
              (n6DeltaPolynomial C 0).totalDegree ≤ M + c := by
  letI : IsIntegral X₀.left := isIntegral_of_irreducibleSpace_of_isReduced _
  obtain ⟨e,_,_,_,v,hv,π,l,_,_,hl,base,hfin,hdom,hred,_,opens,hAff,_,first,
    hne,dense,act⟩ := n6ProjectionSectionFrames g X₀ proper dim L t gen aff surj i hi
  letI : IsFinite π := hfin
  letI : IsDominant π := hdom
  letI : IsReduced (space (Option (Fin g)) K) := hred
  refine ⟨π,?_⟩
  intro j W q
  have hn : Nonempty W := by
    obtain ⟨x,hx⟩ := hne
    exact ⟨⟨x,hx⟩⟩
  letI : Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g))) := hn
  refine ⟨base,hfin,hdom,hAff j,dense,first,hn,?_⟩
  letI := q.toAlgebra
  obtain ⟨faith,finite,m,b,w,A,δ,a,hb,hd,hA,hδ,hδ0,deg,hc,u,hu,expansion⟩ :=
    n6GlobalSectionDeltaExpansion X₀ π base L l (fun k => (opens k).le) (fun k => act k none)
  refine ⟨faith,finite,m,b,w,A,δ,a,(m-1)*(2*a)+a+2,hb,hd,hA,hδ,hδ0,deg,?_⟩
  intro D ρ
  refine ⟨hc,u,hu,?_⟩
  intro G M s x
  obtain ⟨C,eq,_,ev,bound⟩ := expansion M s
  have hx : n6SectionQuotient L (l none) M W (opens none).le
      (n6SectionValue (tensorPower L M) s W) = x := by
    exact n6ActualQuotientEq L (l none) (t i) hl M W (opens none).le first.le _
  refine ⟨C,?_,?_,?_⟩
  · rw [← hx]
    exact eq
  · rw [← hx]
    exact ev
  · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using bound

#print axioms n6ActualSectionProjection
end
end Q484.Projection
