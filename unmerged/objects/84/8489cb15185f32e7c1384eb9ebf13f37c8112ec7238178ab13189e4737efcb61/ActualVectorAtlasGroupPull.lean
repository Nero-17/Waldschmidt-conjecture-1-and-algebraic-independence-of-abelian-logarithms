import Q484.HeightFull.ActualVectorAtlasProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option Elab.async false
variable {S X R T : Scheme.{0}} {U V : S.Opens} (π : X ⟶ S) (σ : S ⟶ R)
local notation "D₀" => pullback (π ≫ σ) (π ≫ σ)
local notation "f₀" => pullback.fst (π ≫ σ) (π ≫ σ)
local notation "g₀" => pullback.snd (π ≫ σ) (π ≫ σ)

def pairBase : D₀ ⟶ pullback σ σ :=
  pullback.lift (f₀ ≫ π) (g₀ ≫ π)
    (by rw [Category.assoc,Category.assoc,pullback.condition])

abbrev BaseCorrection (U V : S.Opens) (σ : S ⟶ R) (B : (pullback σ σ).Opens) :=
  Correction U V (𝟙 S) (pullback.fst σ σ) (pullback.snd σ σ) B



def pullCorrection {B : (pullback σ σ).Opens} {L : (D₀).Opens} (c : BaseCorrection U V σ B) (a : L.toScheme ⟶ B.toScheme)
    (h : a ≫ B.ι = L.ι ≫ pairBase π σ) : Correction U V π f₀ g₀ L where
  first := restrictInput U V a c.first
  secondInput := restrictInput U V a c.secondInput
  first_eq := by
    have hf : pairBase π σ ≫ pullback.fst σ σ = f₀ ≫ π := pullback.lift_fst _ _ _
    rw [represented_foot,c.first_eq,Category.comp_id,← Category.assoc,h,Category.assoc,hf,Category.assoc]
  second_eq := by
    have hg : pairBase π σ ≫ pullback.snd σ σ = g₀ ≫ π := pullback.lift_snd _ _ _
    rw [represented_foot,c.second_eq,Category.comp_id,← Category.assoc,h,Category.assoc,hg,Category.assoc]
  value := a.appTop c.value

theorem pullCorrects {B C : (pullback σ σ).Opens} {L M : (D₀).Opens} (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (c : BaseCorrection U V σ B) (e : BaseCorrection U V σ C)
    (a : L.toScheme ⟶ B.toScheme) (b : M.toScheme ⟶ C.toScheme)
    (ha : a ≫ B.ι = L.ι ≫ pairBase π σ) (hb : b ≫ C.ι = M.ι ≫ pairBase π σ)
    (r : T ⟶ L.toScheme) (t : T ⟶ M.toScheme) (out : Γ(T,⊤))
    (hc : Corrects d c e (r ≫ a) (t ≫ b) out) :
    Corrects d (pullCorrection π σ (L := L) c a ha) (pullCorrection π σ (L := M) e b hb) r t out := by
  have pre {Y Z : Scheme.{0}} (f : T ⟶ Y) (g : Y ⟶ Z) (p : Input U V Z) :
      restrictInput U V f (restrictInput U V g p) = restrictInput U V (f ≫ g) p := by
    cases p <;> simp only [restrictInput,Category.assoc]
  simpa only [Corrects,pullCorrection,pre,Scheme.Hom.comp_appTop,CommRingCat.comp_apply] using hc

#print axioms pullCorrects
end
end Q484.HeightFull.ActualVectorAtlas

