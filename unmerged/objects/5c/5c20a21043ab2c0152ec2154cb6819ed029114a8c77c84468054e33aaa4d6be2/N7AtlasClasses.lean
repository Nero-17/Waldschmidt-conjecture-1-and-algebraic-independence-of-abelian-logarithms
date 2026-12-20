import Q484.HeightFull.N7SpanZeroClass
import Q484.HeightFull.N7ActualSpanGeometry
import Q484.HeightFull.N7ActualSpan
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
local notation "L₀" => AlgebraicClosure K
local notation "X₀" => actualArrowTest L₀ A.variety
local notation "p₀" => actualArrowFirst L₀ A.variety

theorem n7AtlasClasses {H : Type} [add : AddCommGroup H] [modH : Module L₀ H]
    [fin : FiniteDimensional L₀ H] (dim : Module.finrank L₀ H = 1)
    (v : ∀ E : VectorExtension A, L₀ →ₗ[L₀] H)
    (charts : ∀ E : VectorExtension A, E.degree = 1 →
      ∃ (U V : A.variety.left.Opens) (_ : U ⊔ V = ⊤)
        (s : bostBaseOpen A.variety U ⟶ E.total) (t : bostBaseOpen A.variety V ⟶ E.total),
        s ≫ E.projection = bostBaseOpenMap A.variety U ∧
        t ≫ E.projection = bostBaseOpenMap A.variety V ∧
        let P := (p₀).left ⁻¹ᵁ U
        let Q := (p₀).left ⁻¹ᵁ V
        let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
        let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
        let W := bostBaseOpen X₀ (P ⊓ Q)
        let x := bostBaseRestrict X₀ p₀ U ≫ s
        let y := bostBaseRestrict X₀ p₀ V ≫ t
        let D : Bool → Over (Spec (.of K)) := fun j => if j then bostBaseOpen X₀ Q else bostBaseOpen X₀ P
        let r : ∀ j, D j ⟶ E.total := fun j => by { cases j <;> first | exact x | exact y }
        let g : ∀ j, D j ⟶ X₀ := fun j => by { cases j <;> first | exact bostBaseOpenMap X₀ P | exact bostBaseOpenMap X₀ Q }
        let σ := fun j => g j ≫ actualArrowSecond L₀ A.variety
        ∃ (z : Γ(W.left,⊤)) (δ : Γ(W.left,⊤) →+ H),
          a ≫ x = (b ≫ y) * (E.kernel W (fun _ => z)).toMul ∧
          (∀ q, δ q = 0 → ∃ h k, a.left.appTop h - b.left.appTop k = q) ∧
          (∀ h k, δ (a.left.appTop h - b.left.appTop k) = 0) ∧
          (∀ c, δ (z * (a ≫ σ false).left.appTop ((Scheme.ΓSpecIso (.of L₀)).inv c)) = v E c) ∧
          (∀ j, IsOpenImmersion (g j).left) ∧
          (∀ w : (X₀).left, ∃ j, w ∈ Set.range (g j).left) ∧
          (∀ j, g j ≫ p₀ = r j ≫ E.projection) ∧
          a ≫ σ false = b ≫ σ true ∧
          (∀ j (T : Over (Spec (.of K))) (i k : T ⟶ D j), i ≫ σ j = k ≫ σ j →
            (i ≫ r j) ≫ E.projection = (k ≫ r j) ≫ E.projection → i = k) ∧
          (∀ (T : Over (Spec (.of K))) (i : T ⟶ D false) (k : T ⟶ D true),
            i ≫ σ false = k ≫ σ true → (i ≫ r false) ≫ E.projection = (k ≫ r true) ≫ E.projection →
            ∃ f : T ⟶ W, f ≫ a = i ∧ f ≫ b = k) ∧
          ∀ F : VectorExtension A, ∃ (u : ∀ j, D j ⟶ F.total) (d : Fin F.degree → Γ(W.left,⊤)),
            (∀ j, u j ≫ F.projection = r j ≫ E.projection) ∧
            a ≫ u false = (b ≫ u true) * (F.kernel W d).toMul) :
    N7ActualSpanClasses A := by
  have both (E : VectorExtension A) (hd : E.degree = 1) :
      (v E 1 = 0 → actualBostSection E L₀) ∧
      ∀ F : VectorExtension A, ∃ w : Fin F.degree → H, ∀ b : Fin F.degree → L₀,
        (v E ∘ b = w) ↔ ∃ u : ActualArrowOver E F L₀, actualBostAll u b := by
    obtain ⟨U,V,cov,s,t,hs,ht,rest⟩ := charts E hd
    let P := (p₀).left ⁻¹ᵁ U
    let Q := (p₀).left ⁻¹ᵁ V
    let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
    let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
    let D : Bool → Over (Spec (.of K)) := fun j => if j then bostBaseOpen X₀ Q else bostBaseOpen X₀ P
    let g : ∀ j, D j ⟶ X₀ := fun j => by { cases j <;> first | exact bostBaseOpenMap X₀ P | exact bostBaseOpenMap X₀ Q }
    let σ := fun j => g j ≫ actualArrowSecond L₀ A.variety
    let r : ∀ j, D j ⟶ E.total := fun j => by { cases j <;> first | exact bostBaseRestrict X₀ p₀ U ≫ s | exact bostBaseRestrict X₀ p₀ V ≫ t }
    obtain ⟨z,δ,xy,ex,van,sc,op,cg,hg,base,mono,fac,targets⟩ := rest
    constructor
    · exact n7SpanZeroClass E L₀ U V cov s t hs ht hd z xy δ ex (v E) (a ≫ σ false) sc
    intro F
    obtain ⟨u,d,hr,rt⟩ := targets F
    letI : ∀ j, IsOpenImmersion (g j).left := op
    exact n7ActualSpanGeometry (E:=E) (F:=F) (U:=D) σ r u mono a b z base xy d rt δ ex van fac hd hr g cg hg (fun _ => rfl) (v E) sc
  exact ⟨H,add,modH,fin,dim,v,fun E hd => (both E hd).1,fun E hd => (both E hd).2⟩
#print axioms n7AtlasClasses
end Q484.HeightFull
