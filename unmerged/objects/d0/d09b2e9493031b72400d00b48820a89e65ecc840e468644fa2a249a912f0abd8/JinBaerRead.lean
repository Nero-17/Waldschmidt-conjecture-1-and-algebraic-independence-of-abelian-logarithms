import Q484.JointCrystal.JinComparisonRead
import Q484.JointCrystal.Entry75JinBaerPic
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout Q484.Curve
noncomputable section
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option quotPrecheck false
section
variable {L D E : Type} [Field L] [AddCommGroup D] [AddCommGroup E]
def jinBaerDiagramRead (C : CurveBaerDiagram L D) (e : D ≃+ E) : CurveBaerDiagram L E :=
  { C with v := e.toAddMonoidHom.comp C.v }

theorem jinBaerEvaluateRead (C : CurveBaerDiagram L D) (e : D ≃+ E)
    {a b c : D} (h : C.Evaluates a b c) :
    (jinBaerDiagramRead C e).Evaluates (e a) (e b) (e c) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  exact ⟨x,congrArg e h₁,congrArg e h₂,congrArg e h₃⟩
theorem jinBaerEvaluateAt19 (C : CurveBaerDiagram L D) (e : D ≃+ E)
    {a b c : D} {u v : E} (h : C.Evaluates a b c) (hu : e a = u) (hv : e b = v) :
    (jinBaerDiagramRead C e).Evaluates u v (e c) := by
  subst u
  subst v
  exact jinBaerEvaluateRead C e h
end

variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {G H R X Z : Over (Spec (.of L))} {Y : Over (Spec (.of K))}
    [GrpObj X] [IsCommMonObj X] [GrpObj H] [IsCommMonObj H]
    [GrpObj Y] [IsCommMonObj Y] [GrpObj G] [IsCommMonObj G]
    [GrpObj R] [IsCommMonObj R] [GrpObj Z] [IsCommMonObj Z]
variable (A : AbelianVariety K) (N : ℕ)
local notation "Base75" => ambientBase A.variety L
local notation "n" => (Over.pullback (fieldSpecMap K L)).map (A.multiplication (N : ℤ))
local notation "m" => (modelBaseObject A L).multiplication (N : ℤ)
local notation "read" => (jinRowRead (B:=A.variety) (L:=L))
variable (p : G ⟶ ambientBase A.variety L) (s : H ⟶ ambientBase A.variety L) (r : R ⟶ ambientBase A.variety L) [IsMonHom p] [IsMonHom s] [IsMonHom r]

theorem jinPointTransport {U D : Type} [AddCommGroup U] [AddCommGroup D]
    {k : ℕ} {q : U →+ D} {a b : D} {x y : U}
    {hx : k • a = q x} {hy : k • b = q y} (ha : a = b) (hu : x = y) :
    baerPoint k q a x hx = baerPoint k q b y hy := by
  subst b
  subst y
  rfl

theorem jinEvalMove {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] (C : CurveBaerDiagram L W)
    (g : U ≃+ W) (j : V ≃+ W) {x x' : U} {y y' : V} {c : W}
    (h : C.Evaluates (g x) (j y) c) (h₁ : x = x') (h₂ : y = y') :
    C.Evaluates (g x') (j y') c := by
  subst x'
  subst y'
  exact h

def jinFibreReindex {U V W D E : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup D] [AddCommGroup E]
    (e : U ≃+ V) (d : D ≃+ E) (f : V →+ D) (g : W →+ D) (q : U →+ E)
    (h : ∀ z, d (f z) = q (e.symm z)) :
    baerFibre q (d.toAddMonoidHom.comp g) →+ baerFibre f g :=
  AddMonoidHom.mk' (fun z => ⟨(e z.val.1,z.val.2), by
    change f (e z.val.1) = g z.val.2
    apply d.injective
    rw [h,AddEquiv.symm_apply_apply]
    exact z.property⟩) (by
      intro x y
      apply Subtype.ext
      exact Prod.ext (map_add e x.val.1 y.val.1) rfl)
def jinBaerReadFibre : baerFibre (jinReadProjection p) ((jinRowRead (B:=A.variety) (L:=L)).toAddMonoidHom.comp (mapFieldPoints s)) →+
    baerFibre (mapFieldPoints (L:=L) p) (mapFieldPoints (L:=L) s) :=
  jinFibreReindex (markedSelfEquiv G) (read) (mapFieldPoints p) (mapFieldPoints s) (jinReadProjection p) (jinRowRead_map p)

set_option backward.isDefEq.respectTransparency false
theorem jinComparisonAt19 (A : AbelianVariety K) (N : ℕ)
    (p : H ⟶ ambientBase A.variety L) [hp : IsMonHom p]
    (u : X ⟶ H) (v : X ⟶ ambientBase A.variety L) [IsMonHom u] [hv' : IsMonHom v]
    (sq : IsPullback u v p ((modelBaseObject A L).multiplication (N:ℤ)))
    (mulMap : ambientBase A.variety L ⟶ ambientBase A.variety L)
    (sq' : IsPullback u v p mulMap) (hn : ∀ y, jinBaseRead (y ≫ mulMap) = N • jinBaseRead y)
    (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom]
    (a : fieldRows (ambientBase A.variety L) L) (z : fieldRows H L) (h : N • a = mapFieldPoints p z) (b : schemePoints A.variety (Over.mk (fieldSpecMap K L))) (t : schemePoints H (fieldSource L)) (hb : N • b = jinReadProjection p t) (ha : jinRowRead a = b) (ht : (markedSelfEquiv H).symm z = t) :
    jinRowRead (curveComparisonPoints (modelBaseObject A L) N p u v sq φ
      (baerPoint N _ a z h)) =
    jinReadComparison N p mulMap u v sq' hn φ
      (baerPoint N _ b t hb) := by
  letI := curve_multiply_hom (modelBaseObject A L) N
  let c := curveMultiplyPoints (modelBaseObject A L) N p u v sq
  let d := jinPullRead N p mulMap u v sq' hn
  let x := c.symm (baerPoint N _ a z h)
  have hx : c x = baerPoint N _ a z h := c.apply_symm_apply _
  have hv : mapFieldPoints v x = a := congrArg (fun t => t.val.1) hx
  have hu : mapFieldPoints u x = z := congrArg (fun t => t.val.2) hx
  have eq : d ((markedSelfEquiv X).symm x).toMul =
      baerPoint N _ b t hb := by
    apply Subtype.ext
    apply Prod.ext
    · exact (jinRowRead_map v x).symm.trans ((congrArg jinRowRead hv).trans ha)
    · apply Additive.toMul.injective
      exact (jinSelfMap u x).symm.trans ((congrArg (fun y => ((markedSelfEquiv H).symm y).toMul) hu).trans (congrArg Additive.toMul ht))
  change jinRowRead (mapFieldPoints φ.hom x) = jinBaseRead (d.symm _ ≫ φ.hom)
  rw [← eq,d.symm_apply_apply]
  exact jinRowRead_map φ.hom x

theorem jinBaerTransfer19 {D D' U U' V V' W T T' : Type}
    [AddCommGroup D] [AddCommGroup D'] [AddCommGroup U] [AddCommGroup U']
    [AddCommGroup V] [AddCommGroup V'] [AddCommGroup W] [AddCommGroup T] [AddCommGroup T']
    (k : ℕ) (e : U' ≃+ U) (aR : V' ≃+ V) (d : D ≃+ D') (t : T ≃+ T')
    (p₀ : U →+ D) (p₁ : U' →+ D') (r₀ : V →+ D) (r₁ : V' →+ D') (s₀ : W →+ D)
    (pe : ∀ x, d (p₀ x) = p₁ (e.symm x)) (re : ∀ x, d (r₀ x) = r₁ (aR.symm x))
    (F : baerFibre p₀ s₀ →+ V) (overSum : ∀ z, r₀ (F z) = p₀ z.val.1)
    (C : CurveBaerDiagram L T) (δ : D → W → T)
    (srcR : ∀ (a : D) (x : V), k • a = r₀ x → T)
    (srcP : ∀ (a : D) (x : U), k • a = p₀ x → T)
    (dstR : ∀ (a : D') (x : V'), k • a = r₁ x → T')
    (dstP : ∀ (a : D') (x : U'), k • a = p₁ x → T')
    (hr : ∀ a x h b y hy, d a = b → aR.symm x = y → t (srcR a x h) = dstR b y hy)
    (hp : ∀ a x h b y hy, d a = b → e.symm x = y → t (srcP a x h) = dstP b y hy)
    (coord : ∀ a (z : baerFibre p₀ s₀) (h : k • a = p₀ z.val.1),
      C.Evaluates (srcR a (F z) (h.trans (overSum z).symm)) (srcP a z.val.1 h) (δ a z.val.2)) :
    ∃ f : baerFibre p₁ (d.toAddMonoidHom.comp s₀) →+ V',
    ∃ hf : ∀ z, r₁ (f z) = p₁ z.val.1,
    ∀ a (z : baerFibre p₁ (d.toAddMonoidHom.comp s₀)) (h : k • a = p₁ z.val.1),
      (jinBaerDiagramRead C t).Evaluates (dstR a (f z) (h.trans (hf z).symm))
        (dstP a z.val.1 h) (t (δ (d.symm a) z.val.2)) := by
  let l := jinFibreReindex e d p₀ s₀ p₁ pe
  let f := aR.symm.toAddMonoidHom.comp (F.comp l)
  have hl (z) : d (p₀ (l z).val.1) = p₁ z.val.1 :=
    (pe _).trans (congrArg p₁ (e.symm_apply_apply z.val.1))
  have hf (z) : r₁ (f z) = p₁ z.val.1 :=
    (re (F (l z))).symm.trans ((congrArg d (overSum (l z))).trans (hl z))
  refine ⟨f,hf,?_⟩
  intro a z h
  have ha : k • d.symm a = p₀ (l z).val.1 := by
    apply d.injective
    rw [map_nsmul,AddEquiv.apply_symm_apply,hl,h]
  exact jinBaerEvaluateAt19 C t (coord (d.symm a) (l z) ha)
    (hr _ _ _ a (f z) (h.trans (hf z).symm) (d.apply_symm_apply a) rfl)
    (hp _ _ _ a z.val.1 h (d.apply_symm_apply a) (e.symm_apply_apply z.val.1))

set_option maxHeartbeats 500000
theorem jinBaerRead
    (u : X ⟶ G) (v : X ⟶ ambientBase A.variety L) [IsMonHom u] [IsMonHom v]
    (sq : IsPullback u v p m) (sq' : IsPullback u v p n)
    (φ : X ≅ ambientBase Y L) [IsMonHom φ.hom]
    (w : Z ⟶ R) (y : Z ⟶ ambientBase A.variety L) [IsMonHom w] [IsMonHom y]
    (sr : IsPullback w y r m) (sr' : IsPullback w y r n)
    (ψ : Z ≅ ambientBase Y L) [IsMonHom ψ.hom]
    (F : baerFibre (mapFieldPoints (L:=L) p) (mapFieldPoints (L:=L) s) →+ fieldRows R L)
    (overSum : ∀ z, mapFieldPoints r (F z) = mapFieldPoints p z.val.1)
    (C : CurveBaerDiagram L (fieldRows (ambientBase Y L) L))
    (δ : fieldRows Base75 L → fieldRows H L → fieldRows (ambientBase Y L) L)
    (coord : ∀ a (z : baerFibre (mapFieldPoints (L:=L) p) (mapFieldPoints (L:=L) s)) (h : N • a = mapFieldPoints p z.val.1),
      C.Evaluates
        (curveComparisonPoints (modelBaseObject A L) N r w y sr ψ
          (baerPoint N _ a (F z) (h.trans (overSum z).symm)))
        (curveComparisonPoints (modelBaseObject A L) N p u v sq φ
          (baerPoint N _ a z.val.1 h)) (δ a z.val.2)) :
    ∃ f : baerFibre (jinReadProjection p) ((read).toAddMonoidHom.comp (mapFieldPoints s)) →+
        schemePoints R (fieldSource L),
    ∃ hf : ∀ z, jinReadProjection r (f z) = jinReadProjection p z.val.1,
    ∀ a (z : baerFibre (jinReadProjection p) ((read).toAddMonoidHom.comp (mapFieldPoints s))) (h : N • a = jinReadProjection p z.val.1),
      (jinBaerDiagramRead C jinRowRead).Evaluates
        (jinReadComparison N r n w y sr' (jinReadMultiply A N) ψ
          (baerPoint N _ a (f z) (h.trans (hf z).symm)))
        (jinReadComparison N p n u v sq' (jinReadMultiply A N) φ
          (baerPoint N _ a z.val.1 h)) (jinRowRead (δ ((read).symm a) z.val.2)) := by
  exact jinBaerTransfer19 N (markedSelfEquiv G) (markedSelfEquiv R) (read)
    (jinRowRead (B:=Y) (L:=L))
    (mapFieldPoints p) (jinReadProjection p) (mapFieldPoints r) (jinReadProjection r)
    (mapFieldPoints s) (jinRowRead_map p) (jinRowRead_map r) F overSum C δ
    (fun a x h => curveComparisonPoints (modelBaseObject A L) N r w y sr ψ (baerPoint N _ a x h))
    (fun a x h => curveComparisonPoints (modelBaseObject A L) N p u v sq φ (baerPoint N _ a x h))
    (fun a x h => jinReadComparison N r n w y sr' (jinReadMultiply A N) ψ (baerPoint N _ a x h))
    (fun a x h => jinReadComparison N p n u v sq' (jinReadMultiply A N) φ (baerPoint N _ a x h))
    (jinComparisonAt19 A N r w y sr n sr' (jinReadMultiply A N) ψ)
    (jinComparisonAt19 A N p u v sq n sq' (jinReadMultiply A N) φ) coord
#print axioms jinBaerRead
end
end Q484.JointCrystal
