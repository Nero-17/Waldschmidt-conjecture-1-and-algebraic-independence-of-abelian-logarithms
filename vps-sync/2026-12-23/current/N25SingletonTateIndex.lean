import Q484.CrystalFull.ManyTate

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal
attribute [local instance] primeFact
noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The inverse repeats the unique matrix at every index, prime by prime. -/
def n25SingletonTateEquiv (hs : Fintype.card σ = 1) (i : σ) :
    (∀ p : Nat.Primes, equalDet σ ℤ_[p.val]) ≃*
      (∀ p : Nat.Primes, (Frame ℤ_[p.val])ˣ) where
  toFun u p := (u p).val i
  invFun v p := ⟨fun _ => v p, fun _ _ => rfl⟩
  left_inv u := by
    haveI : Subsingleton σ := Fintype.card_le_one_iff_subsingleton.mp hs.le
    funext p
    apply Subtype.ext
    funext j
    exact congrArg (u p).val (Subsingleton.elim i j)
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

theorem n25SingletonTateIndex
    (hd : ∀ g p i j, ((d (some i)).tate g p).val.det = ((d (some j)).tate g p).val.det)
    (hs : Fintype.card σ = 1) (i : σ) (hi : (d (some i)).tate.range.FiniteIndex) :
    (∀ g, n25SingletonTateEquiv hs i (familyTate d hd g) = (d (some i)).tate g) ∧
    (familyTate d hd).range = (d (some i)).tate.range.comap
      (n25SingletonTateEquiv hs i).toMonoidHom ∧
    (familyTate d hd).range.FiniteIndex := by
  let e := n25SingletonTateEquiv hs i
  have same (g : L ≃ₐ[K] L) : e (familyTate d hd g) = (d (some i)).tate g := rfl
  have eq : (familyTate d hd).range = (d (some i)).tate.range.comap e.toMonoidHom := by
    apply le_antisymm
    · rintro _ ⟨g,rfl⟩
      exact ⟨g,(same g).symm⟩
    · intro u hu
      obtain ⟨g,hg⟩ := hu
      exact ⟨g,e.injective ((same g).trans hg)⟩
  refine ⟨same,eq,?_⟩
  rw [eq]
  letI : (d (some i)).tate.range.FiniteIndex := hi
  infer_instance

#print axioms n25SingletonTateEquiv
#print axioms n25SingletonTateIndex
end
end Q484.CrystalFull
