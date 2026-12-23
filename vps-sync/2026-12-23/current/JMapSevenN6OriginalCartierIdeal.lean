import Q484.Projection.Homogenize
import Q484.Projection.Divisor
import Q484.Projection.Veronese
import Q484.Projection.Atlas
import Q484.Local.ProjectiveDivisor

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart Veronese Q484.Local
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem n6CompactIdeal {I K : Type} [Field K] {X : Scheme.{0}}
    [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ space I K)
    [IsClosedImmersion f] (c : I) :
    ∃ J : X.IdealSheafData, ∀ i, J.ideal ⟨_, hyperplane_affine f i⟩ =
      Ideal.span {hyperplaneEq f i c} := by
  choose Y q hqc ht hk using fun k =>
    chartQuotient _ (hyperplane_affine f k) (hyperplaneEq f k c)
  letI : ∀ k, QuasiCompact (q k) := hqc
  let V := fun k => f ⁻¹ᵁ U K k
  let B := fun k => (⟨V k,hyperplane_affine f k⟩ : X.affineOpens)
  have lower (i k : I) :
      Ideal.span {hyperplaneEq f i c} ≤ (q k).ker.ideal (B i) := by
    rw [Scheme.Hom.ker_apply]
    refine Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
    apply hyperplane_pull_zero f i k c (q k) (ht k)
    change hyperplaneEq f k c ∈ RingHom.ker ((q k).app (f ⁻¹ᵁ U K k)).hom
    rw [hk k]
    exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i => (V i : Set X))
    (fun i => (V i).isOpen) (fun x _ => by
      obtain ⟨i,hi⟩ := chartIndex f x
      exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  have coverB : (⨆ i : ↥s, (B i.val).1) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
  let J : X.IdealSheafData := ⨅ i : ↥s, (q i.val).ker
  have upper (i : ↥s) : J.ideal (B i.val) ≤ Ideal.span {hyperplaneEq f i.val c} := by
    unfold J
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
    refine (iInf_le _ i).trans ?_
    rw [Scheme.Hom.ker_apply]
    exact (hk i.val).le
  refine ⟨J,fun i => le_antisymm ?_ ?_⟩
  · have le : J ≤ (q i).ker :=
      Scheme.IdealSheafData.le_of_iSup_eq_top (fun k : ↥s => B k.val) coverB
        (fun k => (upper k).trans (lower k.val i))
    have h : J.ideal (B i) ≤ (q i).ker.ideal (B i) := le (B i)
    rw [Scheme.Hom.ker_apply] at h
    exact h.trans (hk i).le
  · unfold J
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
    exact le_iInf fun k => lower i k.val

private theorem n6CartierCut {I K : Type} [Field K] (A : AbelianVariety K)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f] (c : I)
    (hn : Nonempty (f ⁻¹ᵁ U K c)) :
    ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety),
      EffectiveCartierImmersion j.left ∧ HyperplaneCut f c j.left := by
  by_cases h : Finite I
  · obtain ⟨E,j,hj,cut,_⟩ := projectiveDivisor A f c hn
    exact ⟨E,j,hj,cut⟩
  haveI : CompactSpace A.variety.left := QuasiCompact.compactSpace_of_compactSpace A.variety.hom
  haveI : QuasiSeparatedSpace A.variety.left := quasiSeparatedSpace_of_quasiSeparated A.variety.hom
  haveI := abelian_integral A
  obtain ⟨J,hJ⟩ := n6CompactIdeal f c
  obtain ⟨E,j,hj,cut⟩ := idealCut_exists (A := A.variety) J f c hJ
  exact ⟨E,j,hyperplane_cartier f c j.left hn cut,cut⟩

private theorem n6PullSection {I K : Type} [Field K] {X : Scheme.{0}}
    (g : X ⟶ space I K) (i : I) (V : X.Opens) (hv : V = g ⁻¹ᵁ U K i)
    (u : V.toScheme ⟶ space I K) (hu : u = V.ι ≫ g) (ht : u ⁻¹ᵁ U K i = ⊤)
    (a : Γ(space I K,U K i)) :
    pull u i ht a = V.topIso.inv (g.appLE (U K i) V hv.le a) := by
  subst u
  subst V
  let W := g ⁻¹ᵁ U K i
  have hw : W.topIso.inv = W.ι.appLE W ⊤ W.ι_preimage_self.ge := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    rfl
  have eq := Scheme.Hom.appLE_comp_appLE W.ι g (U K i) W ⊤ le_rfl W.ι_preimage_self.ge
  rw [← hw] at eq
  exact ConcreteCategory.congr_hom eq.symm a

private theorem n6CartierTransfer {X Y Z : Scheme.{0}} (j : Y ⟶ X) (g : X ⟶ Z)
    (U' : Z.Opens) (a : Γ(Z,U')) (V : X.Opens) (hv : V = g ⁻¹ᵁ U')
    (b : Γ(X,V)) (eq : g.appLE U' V hv.le a = b)
    (cut : ∀ z : Γ(X,g ⁻¹ᵁ U'), j.app _ z = 0 ↔ g.app U' a ∣ z) :
    ∀ z : Γ(X,V), j.app V z = 0 ↔ b ∣ z := by
  subst V
  rw [Scheme.Hom.appLE_eq_app] at eq
  rw [← eq]
  exact cut

private theorem n6ChartCut {I K : Type} [Field K] {X Y : Scheme.{0}}
    (e : X ⟶ space I K) (H : MvPolynomial I K) (d : ℕ)
    (f : space I K ⟶ space (Coord I) K)
    (chart : ∀ k, (U K k).ι ≫ f = fromChart K k (diag k) (chartMap H d k))
    (pre : ∀ k, f ⁻¹ᵁ U K k = Proj.basicOpen (grading I K) (forms H d k))
    (j : Y ⟶ X) (cut : HyperplaneCut (e ≫ f) none j) (k : I) :
    ∀ b : Γ(X,e ⁻¹ᵁ U K k), j.app (e ⁻¹ᵁ U K k) b = 0 ↔
      e.app (U K k) (chartEquiv K k (specialize K k H)) ∣ b := by
  let V := e ⁻¹ᵁ U K k
  let t := e ∣_ U K k
  have hv : V = (e ≫ f) ⁻¹ᵁ U K (diag k) := by
    unfold V
    rw [Scheme.Hom.comp_preimage,pre,basicOpen_forms_diag]
  have ht : t ≫ (U K k).ι = V.ι ≫ e := morphismRestrict_ι e (U K k)
  have hf : t ≫ fromChart K k (diag k) (chartMap H d k) = V.ι ≫ e ≫ f := by
    rw [← chart, ← Category.assoc, ht, Category.assoc]
  refine n6CartierTransfer j (e ≫ f) (U K (diag k))
    (sectionEquiv K (diag k) (ratio K (diag k) none)) V hv _ ?_ (cut (diag k))
  apply (ConcreteCategory.bijective_of_isIso V.topIso.inv).1
  have h := chart_coord H d k t none
  unfold coord homValue at h
  rw [n6PullSection (e ≫ f) (diag k) V hv _ hf,
    n6PullSection e k V rfl _ ht, Scheme.Hom.appLE_eq_app] at h
  exact h

theorem n6OriginalCartierIdeal {K I : Type} [Field K]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i : I) (p : poly K i)
    (δ' : Γ(A.variety.left,e ⁻¹ᵁ U K i))
    (hδ : δ' = e.app (U K i) (chartEquiv K i p)) (hn : δ' ≠ 0) :
    let d := p.totalDegree
    let H := MvPolynomial.X i * chartHomogenize i p d
    let D := A.variety.left.basicOpen δ'
    H.IsHomogeneous (d+1) ∧ specialize K i H = p ∧
    e ⁻¹ᵁ Proj.basicOpen (grading I K) H = D ∧
    ∃ f : space I K ⟶ space (Coord I) K, IsClosedImmersion (e ≫ f) ∧
      (e ≫ f) ≫ projection (Coord I) K = A.variety.hom ∧
      (∀ k, (U K k).ι ≫ f = fromChart K k (diag k) (chartMap H d k)) ∧
      (∀ k, f ⁻¹ᵁ U K k = Proj.basicOpen (grading I K) (forms H d k)) ∧
      (e ≫ f) ⁻¹ᵁ U K none = D ∧
      ∃ (E : Over (Spec (.of K))) (j : E ⟶ A.variety),
        EffectiveCartierImmersion j.left ∧ HyperplaneCut (e ≫ f) none j.left ∧
        Set.range j.left = (D : Set A.variety.left)ᶜ ∧
        (∀ k, ∀ b : Γ(A.variety.left,e ⁻¹ᵁ U K k), j.left.app (e ⁻¹ᵁ U K k) b = 0 ↔
          e.app (U K k) (chartEquiv K k (specialize K k H)) ∣ b) ∧
        ∀ b : Γ(A.variety.left,e ⁻¹ᵁ U K i), j.left.app (e ⁻¹ᵁ U K i) b = 0 ↔ δ' ∣ b := by
  intro d H D
  have hg : (chartHomogenize i p d).IsHomogeneous d :=
    chartHomogenize_homogeneous i p le_rfl
  have hh : H.IsHomogeneous (d+1) := by
    rw [Nat.add_comm]
    exact (isHomogeneous_X K i).mul hg
  have hs : specialize K i H = p := by
    unfold H
    rw [map_mul,specialize_self,one_mul,specialize_chartHomogenize]
  have cut : e ⁻¹ᵁ Proj.basicOpen (grading I K) H = D := by
    unfold H D
    rw [basicOpen_specialize K i _ hg,specialize_chartHomogenize,
      Scheme.preimage_basicOpen,hδ]
  obtain ⟨f,hc,hf,chart,pre⟩ := reembed_map A e he H hh
  have op : (e ≫ f) ⁻¹ᵁ U K none = D := by
    rw [Scheme.Hom.comp_preimage,pre,forms]
    exact cut
  have ne : Nonempty ((e ≫ f) ⁻¹ᵁ U K none) := by
    rw [op]
    have inhabitedA : Nonempty A.variety.left := ⟨pointSupport A.variety A.origin⟩
    have denseD : Dense (D : Set A.variety.left) :=
      (dense_affine_basicOpen A ((affine_U K i).preimage e) δ' hn).2
    exact denseD.nonempty.to_subtype
  obtain ⟨E,j,hj,hcut⟩ := n6CartierCut A (e ≫ f) none ne
  haveI : IsClosedImmersion j.left := hj.1
  have all := n6ChartCut e H d f chart pre j.left hcut
  refine ⟨hh,hs,cut,f,hc,hf,chart,pre,op,E,j,hj,hcut,?_,all,?_⟩
  · rw [hyperplane_range (e ≫ f) none j.left hcut,op]
  · intro b
    have eq := all i b
    rw [hs,← hδ] at eq
    exact eq

#print axioms n6OriginalCartierIdeal
end Q484.Projection
