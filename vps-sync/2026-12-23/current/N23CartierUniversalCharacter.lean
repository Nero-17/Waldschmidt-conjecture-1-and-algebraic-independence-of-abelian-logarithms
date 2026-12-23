import N23CartierIdentityIdeal

namespace Q484.CrystalFull
open Module
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

universe u

theorem n23CharacterAlgebra {k R H : Type u} [Field k] [CommRing R] [Algebra k R]
    [CommGroup H]
    (pair : ∀ (T : Type u) [CommRing T] [Algebra k T], (R →ₐ[k] T) ≃ (H →* Tˣ))
    (natural : ∀ (T U : Type u) [CommRing T] [CommRing U] [Algebra k T] [Algebra k U]
      (φ : R →ₐ[k] T) (f : T →ₐ[k] U) (h : H),
      (pair U (f.comp φ) h : U) = f (pair T φ h : T)) :
    ∃ e : R ≃ₐ[k] MonoidAlgebra k H,
      ∀ (T : Type u) [CommRing T] [Algebra k T] (φ : R →ₐ[k] T) (h : H),
        φ (e.symm (MonoidAlgebra.of k H h)) = (pair T φ h : T) := by
  let M := MonoidAlgebra k H
  let χ : H →* R := (Units.coeHom R).comp (pair R (AlgHom.id k R))
  let g : M →ₐ[k] R := MonoidAlgebra.lift k R H χ
  let τ : H →* Mˣ := (MonoidAlgebra.of k H).toHomUnits
  let f := (pair M).symm τ
  have hf : pair M f = τ := (pair M).apply_symm_apply τ
  have gen (h : H) : g (MonoidAlgebra.of k H h) = (pair R (AlgHom.id k R) h : R) :=
    MonoidAlgebra.lift_of χ h
  have ev (T : Type u) [CommRing T] [Algebra k T] (φ : R →ₐ[k] T) (h : H) :
      φ (g (MonoidAlgebra.of k H h)) = (pair T φ h : T) := by
    have n := natural R T (AlgHom.id k R) φ h
    rw [AlgHom.comp_id] at n
    exact (congrArg φ (gen h)).trans n.symm
  have fg : f.comp g = AlgHom.id k M := by
    apply (MonoidAlgebra.lift k M H).symm.injective
    apply MonoidHom.ext
    intro h
    change f (g (MonoidAlgebra.of k H h)) = MonoidAlgebra.of k H h
    rw [ev,hf] <;> rfl
  have gf : g.comp f = AlgHom.id k R := by
    apply (pair R).injective
    apply MonoidHom.ext
    intro h
    apply Units.ext
    have n := natural M R f g h
    rw [hf] at n
    exact n.trans (gen h)
  exact ⟨AlgEquiv.ofAlgHom f g fg gf,ev⟩

theorem n23CartierUniversalCharacter {k B G : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
    [CommRing B] [HopfAlgebra k B] [FiniteDimensional k B] [CommGroup G]
    (S : Subgroup G) [Finite S] (a d' : ℕ) (odd : Odd d')
    (size : Nat.card S = 2^a * d') (points : Nat.card (B →ₐ[k] k) = 2^a)
    (dim : finrank k B = (2^a)^2) (I : Ideal B)
    (pair : ∀ (T : Type u) [CommRing T] [Algebra k T],
      ((B ⧸ I) →ₐ[k] T) ≃ (↥(n23PowerKernel S (2^a)) →* Tˣ))
    (natural : ∀ (T U : Type u) [CommRing T] [CommRing U] [Algebra k T] [Algebra k U]
      (φ : (B ⧸ I) →ₐ[k] T) (f : T →ₐ[k] U) (h : n23PowerKernel S (2^a)),
      (pair U (f.comp φ) h : U) = f (pair T φ h : T))
    (kill : I ≤ RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom) :
    let P := Bialgebra.counitAlgHom k B
    let H := n23PowerKernel S (2^a)
    ∃ e : (B ⧸ I) ≃ₐ[k] MonoidAlgebra k ↥H,
      (∀ (T : Type u) [CommRing T] [Algebra k T] (φ : (B ⧸ I) →ₐ[k] T) (h : H),
        φ (e.symm (MonoidAlgebra.of k ↥H h)) = (pair T φ h : T)) ∧
      ∃ b : B, b * b = b ∧
        (∀ Q : B →ₐ[k] k, Q b = if Q = P then 1 else 0) ∧
        I = Ideal.span ({1 - b} : Set B) ∧
        finrank k (B ⧸ (I.restrictScalars k)) = 2^a ∧
        (∀ Q : B →ₐ[k] k, I ≤ RingHom.ker Q.toRingHom → Q = P) ∧
        n23CartierPoint I e = P := by
  intro P H
  obtain ⟨e,ev⟩ := n23CharacterAlgebra (k := k) (R := B ⧸ I) (H := ↥H) pair natural
  exact ⟨e,ev,n23CartierIdentityIdeal S a d' odd size points dim I e kill⟩

#print axioms n23CharacterAlgebra
#print axioms n23CartierUniversalCharacter
end
end Q484.CrystalFull
