import Q484.HeightFull.ActualBostSectionOpen
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Rank Q484.Curve
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]
variable {A : AbelianVariety K}
  (E : VectorExtension A) (L : Type) [Field L] [Algebra K L]
local notation "X₀" => actualArrowTest L A.variety
local notation "p₀" => actualArrowFirst L A.variety

theorem n7SpanZeroClass (U V : A.variety.left.Opens) (cover : U ⊔ V = ⊤)
    (s : bostBaseOpen A.variety U ⟶ E.total) (t : bostBaseOpen A.variety V ⟶ E.total)
    (hs : s ≫ E.projection = bostBaseOpenMap A.variety U)
    (ht : t ≫ E.projection = bostBaseOpenMap A.variety V)
    (hd : E.degree = 1) :
    let P := (p₀).left ⁻¹ᵁ U
    let Q := (p₀).left ⁻¹ᵁ V
    let a := bostBaseOpenLE X₀ (inf_le_left (a := P) (b := Q))
    let b := bostBaseOpenLE X₀ (inf_le_right (a := P) (b := Q))
    let W := bostBaseOpen X₀ (P ⊓ Q)
    let x := bostBaseRestrict X₀ p₀ U ≫ s
    let y := bostBaseRestrict X₀ p₀ V ≫ t
    ∀ (z : Γ(W.left,⊤)), a ≫ x = (b ≫ y) * (E.kernel W (fun _ => z)).toMul →
      ∀ {H : Type} [AddCommGroup H] (δ : Γ(W.left,⊤) →+ H),
        (∀ q, δ q = 0 → ∃ h k, a.left.appTop h - b.left.appTop k = q) →
        ∀ (v : L → H) (σ : W ⟶ Over.mk (fieldSpecMap K L)),
          (∀ c, δ (z * σ.left.appTop ((Scheme.ΓSpecIso (.of L)).inv c)) = v c) →
          v 1 = 0 → actualBostSection E L := by
  intro P Q a b W x y z hz H inst δ exactness v σ scale zero
  obtain ⟨w,hw,split⟩ := actualBostSectionOpen E L U V cover s t hs ht hd
  have eq : (E.kernel W (fun _ => w)).toMul = (E.kernel W (fun _ => z)).toMul :=
    mul_left_cancel (hw.symm.trans hz)
  have same : (fun _ : Fin E.degree => w) = (fun _ : Fin E.degree => z) :=
    E.faithful W (congrArg Additive.ofMul eq)
  have wz : w = z := congrFun same ⟨0,by omega⟩
  apply split δ exactness
  rw [wz]
  simpa only [map_one,mul_one] using (scale 1).trans zero

#print axioms n7SpanZeroClass
end Q484.HeightFull
