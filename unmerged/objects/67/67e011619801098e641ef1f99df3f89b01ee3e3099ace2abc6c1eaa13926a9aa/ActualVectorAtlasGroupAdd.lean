import Q484.HeightFull.ActualVectorAtlasGroupPull
import Q484.HeightFull.ActualVectorAtlasLaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
variable {S X R : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

def productBase (π : X ⟶ S) (σ : S ⟶ R) (add : pullback σ σ ⟶ S) :
    pullback (π ≫ σ) (π ≫ σ) ⟶ S :=
  pullback.lift (pullback.fst (π ≫ σ) (π ≫ σ) ≫ π)
    (pullback.snd (π ≫ σ) (π ≫ σ) ≫ π)
    (by rw [Category.assoc,Category.assoc,pullback.condition]) ≫ add

variable (π : X ⟶ S) (σ : S ⟶ R)
local notation "D₀" => pullback (π ≫ σ) (π ≫ σ)
local notation "f₀" => pullback.fst (π ≫ σ) (π ≫ σ)
local notation "g₀" => pullback.snd (π ≫ σ) (π ≫ σ)

theorem addFromBase (d : Γ((I₀).toScheme,⊤))
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (add : pullback σ σ ⟶ S) {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (cover : iSup (Sum.elim B C) = ⊤)
    (p : ∀ k, (B k).toScheme ⟶ U.toScheme) (q : ∀ l, (C l).toScheme ⟶ V.toScheme)
    (hp : ∀ k, p k ≫ U.ι = (B k).ι ≫ add)
    (hq : ∀ l, q l ≫ V.ι = (C l).ι ≫ add)
    (c : ∀ k, BaseCorrection U V σ (B k)) (e : ∀ l, BaseCorrection U V σ (C l))
    (left : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (B l).toScheme),
      a ≫ (B k).ι = b ≫ (B l).ι → Corrects d (c k) (c l) a b 0)
    (right : ∀ k l (T : Scheme.{0}) (a : T ⟶ (C k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (C k).ι = b ≫ (C l).ι → Corrects d (e k) (e l) a b 0)
    (cross : ∀ k l (T : Scheme.{0}) (a : T ⟶ (B k).toScheme) (b : T ⟶ (C l).toScheme),
      a ≫ (B k).ι = b ≫ (C l).ι → ∀ x : T ⟶ (I₀).toScheme,
      x ≫ (I₀).ι = (a ≫ p k) ≫ U.ι → Corrects d (c k) (e l) a b (x.appTop d)) :
    ∃ m : D₀ ⟶ X, m ≫ π = productBase π σ add ∧
      (∀ k, ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ B k) (c k)
        (IsOpenImmersion.lift (B k).ι (((pairBase π σ) ⁻¹ᵁ B k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ B k).ι ≫ m =
          homOfVector ((IsOpenImmersion.lift (B k).ι (((pairBase π σ) ⁻¹ᵁ B k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ p k)
          (fun _ : Unit => z) ≫ i) ∧
      (∀ k, ∃ z, Computes i j (pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ C k) (e k)
        (IsOpenImmersion.lift (C k).ι (((pairBase π σ) ⁻¹ᵁ C k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property))
          (IsOpenImmersion.lift_fac _ _ _)) z ∧
        ((pairBase π σ) ⁻¹ᵁ C k).ι ≫ m =
          homOfVector ((IsOpenImmersion.lift (C k).ι (((pairBase π σ) ⁻¹ᵁ C k).ι ≫ pairBase π σ)
          (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)) ≫ q k)
          (fun _ : Unit => z) ≫ j) := by
  let F := pairBase π σ
  let L := fun k => F ⁻¹ᵁ B k
  let M := fun k => F ⁻¹ᵁ C k
  let a := fun k => IsOpenImmersion.lift (B k).ι ((L k).ι ≫ F)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  let b := fun k => IsOpenImmersion.lift (C k).ι ((M k).ι ≫ F)
    (by rw [Scheme.Opens.range_ι]; rintro _ ⟨y,rfl⟩; exact y.property)
  have ha (k) : a k ≫ (B k).ι = (L k).ι ≫ F := IsOpenImmersion.lift_fac _ _ _
  have hb (k) : b k ≫ (C k).ι = (M k).ι ≫ F := IsOpenImmersion.lift_fac _ _ _
  have cv : iSup (Sum.elim L M) = ⊤ := by
    apply top_unique
    intro x _
    have hx : F x ∈ iSup (Sum.elim B C) := by rw [cover]; trivial
    obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    apply TopologicalSpace.Opens.mem_iSup.mpr
    exact ⟨k,by cases k <;> exact hk⟩
  have liftEq {T : Scheme.{0}} {Y Z : (pullback σ σ).Opens} {J H : (D₀).Opens}
      {u : J.toScheme ⟶ Y.toScheme} {v : H.toScheme ⟶ Z.toScheme}
      (hu : u ≫ Y.ι = J.ι ≫ F) (hv : v ≫ Z.ι = H.ι ≫ F)
      {r : T ⟶ J.toScheme} {t : T ⟶ H.toScheme} (h : r ≫ J.ι = t ≫ H.ι) :
      (r ≫ u) ≫ Y.ι = (t ≫ v) ≫ Z.ι := by
    rw [Category.assoc,hu,← Category.assoc,h,Category.assoc,Category.assoc,hv]
  obtain ⟨m,z,w,hm,hz,hw⟩ := addOnProduct U V π σ d i j hi hj glue add L M cv
    (fun k => a k ≫ p k) (fun k => b k ≫ q k)
    (fun k => by rw [Category.assoc,hp,← Category.assoc,ha,Category.assoc]; rfl)
    (fun k => by rw [Category.assoc,hq,← Category.assoc,hb,Category.assoc]; rfl)
    (fun k => pullCorrection π σ (L := (pairBase π σ) ⁻¹ᵁ B k) (c k) (a k) (ha k))
    (fun k => pullCorrection π σ (e k) (b k) (hb k))
    (fun k l T r t h => pullCorrects π σ d _ _ _ _ (ha k) (ha l) r t _
      (left k l T _ _ (liftEq (ha k) (ha l) h)))
    (fun k l T r t h => pullCorrects π σ d _ _ _ _ (hb k) (hb l) r t _
      (right k l T _ _ (liftEq (hb k) (hb l) h)))
    (fun k l T r t h x hx => pullCorrects π σ d _ _ _ _ (ha k) (hb l) r t _
      (cross k l T _ _ (liftEq (ha k) (hb l) h) x (by simpa only [Category.assoc] using hx)))
  exact ⟨m,hm,(fun k => ⟨z k,hz k⟩),fun k => ⟨w k,hw k⟩⟩

#print axioms addFromBase
end
end Q484.HeightFull.ActualVectorAtlas

