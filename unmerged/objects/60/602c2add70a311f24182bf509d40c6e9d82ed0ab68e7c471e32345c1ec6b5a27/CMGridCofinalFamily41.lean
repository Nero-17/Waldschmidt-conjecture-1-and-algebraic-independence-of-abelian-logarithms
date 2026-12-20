import Q484.SignedFull.CMGridCofinal39
import Q484.SignedFull.CMTripleBasis22
import Q484.SignedFull.ArbitraryGridMarks
import Q484.SignedFull.CharacterAll
import Q484.SignedFull.CommonFieldIsogeny
import Q484.SignedFull.FamilyTheorem
import Q484.SignedFull.RationalTriplePull

namespace Q484.Signed
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Mixed Q484.Rank
open scoped Classical TensorProduct Matrix

local instance cofinalCMPrime41 (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
theorem cmGridCofinalFamily41 {I : Type} {ι : I → Type} [∀ i, Nonempty (ι i)] [∀ i, DecidableEq (ι i)]
    [∀ i, Fintype (ι i)]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (ha' : E'.a₂ ∈ F) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (tests : ∀ t : Finset I, ∃ s : Finset I, t ⊆ s ∧ ∃ _order : LinearOrder (Σ i : ↥s, ι i.val),
      letI := _order
      letI := colFintype (Σ i : ↥s, ι i.val) (PairIndex (Σ i : ↥s, ι i.val))
      CMFiniteGridTests (ι := fun i : ↥s => ι i.val) (fun i => W i.val) p K F E'
        (fun i => D i.val) g hg ha' h1' h3' (fun i => v i.val))
    (H : ∀ i, Sym2 (ι i) → K)
    (hH : ∀ i a c, H i s(a,c) = heightPolar ((D i).result g hg ha' h1' h3').height (v i a) (v i c))
    (odd : 2 < p.val) (ap : I → ℤ) (hss : ∀ i, (p.val : ℤ) ∣ ap i)
    (b : ∀ i, Module.Basis (ι i) ℤ (((W i).map (Int.castRingHom ℚ)).Point ⧸
      Submodule.torsion ℤ ((W i).map (Int.castRingHom ℚ)).Point))
    (hv : ∀ i j, (Submodule.torsion ℤ _).mkQ (v i j) = b i j)
    {L G : Type} [Field L] [Algebra ℚ L] [Group G]
    [Module L (ℚ ⊗[ℤ] E'.toAffine.Point)] [IsScalarTower ℚ L (ℚ ⊗[ℤ] E'.toAffine.Point)]
    (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hfix : ∀ a : L, σ a = a → ∃ b : ℚ, algebraMap ℚ L b = a)
    (hσ : ∃ x : L, σ x ≠ x) :
    let V := ℚ ⊗[ℤ] E'.toAffine.Point
    let P := fun i j => rationalTensor E'.toAffine.Point
      ((D i).isog.φ (bernardiShortPoint (W i) (D i).hW K (v i j)))
    ∀ τ : I → V →+ V, (∀ i (a : L) (x : V), τ i (a • x) = σ a • τ i x) →
      (∀ i j, τ i (P i j) = P i j) →
      ∀ χ : I → G →* L, ∀ ρ : G → Module.End L V,
      (∀ g i j, ρ g (P i j) = χ i g • P i j) →
      ∀ (Hom : I → I → Type*) [∀ i j, AddCommGroup (Hom i j)] [∀ i j, Module L (Hom i j)]
        (action : ∀ i j, G → Module.End L (Hom i j)) (conj : ∀ i j, Hom i j →+ Hom i j),
        (∀ i j, Function.Involutive (conj i j)) →
        (∀ i j (c : L) (w : Hom i j), conj i j (c • w) = σ c • conj i j w) →
        (∀ i j (w : Hom i j), (∀ g, action i j g w = w) →
          ∀ g, action i j g (conj i j w) = conj i j w) →
        ∀ comp : ∀ i j, Hom i j, (∀ i j, i ≠ j → comp i j ≠ 0) →
        (∀ i j g, χ j g • action i j g (comp i j) = χ i g • comp i j) →
        (∀ i j, i ≠ j → ∀ w : Hom i j, (∀ g, action i j g w = w) → conj i j w = w → w = 0) →
      let E := fun i => (bernardiCurve (W i)).map (algebraMap ℚ K)
      ∀ (σp : ∀ i, SigmaBernardiIsogeny (E i) E' F → SigmaBernardiIsogeny (E i) E' F)
    (pull dual : ∀ i, SigmaBernardiIsogeny (E i) E' F → Matrix (Fin 2) (Fin 2) F)
    (hdual : ∀ i g, dual i g * pull i g = (@Fintype.card _ g.kernel : F) • 1)
    (T : Matrix (Fin 2) (Fin 2) K) (Ti : I → Matrix (Fin 2) (Fin 2) K)
    (nat : ∀ i g, ∀ v : Fin 2 → K,
      (algebraMap F K).mapMatrix (pull i g) *ᵥ (T *ᵥ v) =
      Ti i *ᵥ ((algebraMap F K).mapMatrix (pull i (σp i g)) *ᵥ v))
    (J P₀ Q₀ Dσ : Matrix (Fin 2) (Fin 2) K) {a b : K} (hab : a ≠ b)
    (conj : Dσ = !![a,0;0,b] ∨ Dσ = !![b,0;0,a])
    (cmNat : ∀ v : Fin 2 → K, !![a,0;0,b] *ᵥ (J *ᵥ v) = J *ᵥ (Dσ *ᵥ v))
    (htr : J.trace ∈ (⊥ : IntermediateField F K))
    (hd : J.det ∈ (⊥ : IntermediateField F K)) (hne : J.det ≠ 0)
    (hp : P₀ ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (hq : Q₀ ∈ cmMatrices (⊥ : IntermediateField F K).toSubfield)
    (ht : T = Q₀ * J * P₀),
      CMFamilyTheorem F T Ti (fun i => ((D i).result g hg ha' h1' h3').q ∘ v i) H p.val ap ∧
      let M := algebraicClosure (matrixField F T) K
      ∀ {i j : I} {A : Submodule M (ι i → M)} {B : Submodule M (ι j → M)}
        {κ τ' : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
        [Fintype τ'] [DecidableEq τ'] [Nonempty τ']
        (a' : Module.Basis κ M A) (b' : Module.Basis τ' M B) {c e : M},
        cmFormValue (cmColumns a') c (((D i).result g hg ha' h1' h3').q ∘ v i) (H i) = 0 →
        cmFormValue (cmColumns b') e (((D j).result g hg ha' h1' h3').q ∘ v j) (H j) = 0 →
        (⟨i,A,c⟩ : Σ k, Submodule M (ι k → M) × M) = ⟨j,B,e⟩ := by
  intro V P τ hτ hP χ ρ he Hom _ _ action conj hconj semi stable comp hne law separate
  intro E σp pull dual hdual T Ti nat J P₀ Q₀ Dσ a b₀ hab galois cmNat htr hd hdet hp hq ht
  have independent := (cm_character_all W p K F E' D v b hv σ hinv hfix hσ τ hτ hP χ ρ he
    Hom action conj hconj semi stable comp hne law separate).2
  have marks := cmGridCofinal39 W p K F E' D g hg ha' h1' h3' v independent tests H hH
  obtain ⟨common,bound,closedBound⟩ := cm_isogeny_common_field F E E' (fun i => (D i).isog) σp pull dual
    hdual T Ti nat J P₀ Q₀ Dσ hab galois cmNat htr hd hdet hp hq ht
  refine ⟨(family_of_marks (fun i => ((D i).result g hg ha' h1' h3').q ∘ v i) H marks T bound).complete
    Ti common odd ap hss,?_⟩
  intro M i j A B κ τ' _ _ _ _ _ _ a' b' c e hw hu
  let _ : IsScalarTower F M K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact cmTripleBasis22 (F := F) (K := M) (L := K)
    (fun k => ((D k).result g hg ha' h1' h3').q ∘ v k) H marks closedBound a' b' hw hu

#print axioms cmGridCofinalFamily41
end Q484.Signed

