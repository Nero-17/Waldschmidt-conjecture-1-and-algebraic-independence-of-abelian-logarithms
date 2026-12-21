import Q484.SingleCrystal.ChainVectorSection
import Q484.HeightComplex.VectorMarkedGalois
import Q484.HeightComplex.VectorNatural
import Q484.HeightComplex.PoleTorus
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace ManyNodeVectorModel
variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    {N : ℕ} [NeZero N] (M : ManyNodeVectorModel K)

theorem value_equivariant (g : F ≃ₐ[K] F) (Y : M.E.ambientPoints F) :
    g (M.value Y) = M.value (g • Y) := by
  have mem : (M.E.project _ (g • Y)).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2 ↔
      (M.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2 :=
    change_mem g.toAlgHom _ (M.E.project _ Y).toMul
  by_cases hy : (M.E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2
  · obtain ⟨b,hb⟩ := vectorSection M.E M.e M.s M.hs 2
    have hy' := mem.mpr hy
    rw [M.value_eq Y hy,M.value_eq _ hy',map_div₀,g.commutes,hb F _ hy M.k,hb F _ hy' M.k]
    exact congrArg (fun x => x / algebraMap K F M.c)
      (vectorEvalGalois M.E _ (b M.k) g Y (g • Y) hy hy' rfl)
  · simp only [value,dif_neg hy,dif_neg (mt mem.mp hy),map_zero]

theorem pure_equivariant (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (g : F ≃ₐ[K] F) (u : M.A.pointsOver F) : M.pure β (g • u) = g • M.pure β u := by
  by_cases hu : N • u = 0
  · obtain ⟨pr,kill⟩ := manyNodeVectorPure M.E M.e β ⟨u,hu⟩
    refine M.pure_eq β _ _ ?_ ?_
    · rw [show M.pure β u = _ from dif_pos hu]
      exact congrArg (fun x => g • x) pr
    · rw [show M.pure β u = _ from dif_pos hu,← smul_comm g N,kill,smul_zero]
  · have hn : N • (g • u) ≠ 0 := by
      rw [← smul_comm g N]
      exact (not_congr (map_eq_zero_iff (DistribMulAction.toAddEquiv (M.A.pointsOver F) g)
        (DistribMulAction.toAddEquiv (M.A.pointsOver F) g).injective)).mpr hu
    simp only [pure,dif_neg hu,dif_neg hn,smul_zero]

#print axioms value_equivariant
#print axioms pure_equivariant
variable {I Z : Type} [AddCommGroup Z] [DistribMulAction (F ≃ₐ[K] F) Z]
    (M₀ M₁ : ManyNodeVectorModel K)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → M₁.E.ambientPoints F))
    (hp : ∀ (g : F ≃ₐ[K] F) z i, p (g • z) i = g • p z i)

include hp in
theorem vector_equivariant (g : F ≃ₐ[K] F) (r : ZMod N) (z : Z)
    (a : Fin 2 → M₀.A.pointsOver F) (b : Fin 2 → M₁.A.pointsOver F) :
    ∀ i, g (vector M₀ M₁ β₀ β₁ p r z a b i) =
      vector M₀ M₁ β₀ β₁ p r (g • z) (fun j => g • a j) (fun j => g • b j) i := by
  rintro (i | ⟨_ | _,j⟩)
  · simp only [vector,hp,M₁.value_equivariant]
  · simp only [vector,M₀.pure_equivariant,M₀.value_equivariant]
  · simp only [vector,M₁.pure_equivariant,M₁.value_equivariant]

include hp in
theorem vector_tor_equivariant {J : I → Type} (mark : ∀ i, J i → M₁.A.pointsOver F)
    {T : ∀ i, J i → Type} [∀ i j, AddCommGroup (T i j)]
    [∀ i j, DistribMulAction (F ≃ₐ[K] F) (T i j)]
    (π : ∀ i j, T i j →+ M₁.A.pointsOver F) (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
    (S : ∀ i j, M₁.A.pointsOver F → T i j) (hs : ∀ i j b, π i j (S i j b) = b)
    (lift : ∀ i j, Z →+ T i j)
    (proj : ∀ i j z, π i j (lift i j z) = M₁.E.project _ (p z i))
    (hl : ∀ (g : F ≃ₐ[K] F) i j z, lift i j (g • z) = g • lift i j z)
    (section_map : ∀ (g : F ≃ₐ[K] F) i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
      g • S i j b = S i j (g • b))
    (kernel_map : ∀ (g : F ≃ₐ[K] F) i j (x y : (π i j).ker), g • x.val = y.val →
      g ((κ i j x).toMul : F) = ((κ i j y).toMul : F)) :
    let base := fun z i => M₁.E.project _ (p z i)
    let vec := vector M₀ M₁ β₀ β₁ p
    let tor := fun (r : ZMod N) z (_ : Fin 2 → M₀.A.pointsOver F) (b : Fin 2 → M₁.A.pointsOver F) =>
      hpMarkedTor π κ S hs (fun i j => lift i j) r z (fun _ => b)
    (∀ (g : F ≃ₐ[K] F) (r : ZMod N) z a b, manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i) ∧
    (∀ (g : F ≃ₐ[K] F) (r : ZMod N) z a b, manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j) := by
  intro base vec tor
  have hb : ∀ (g : F ≃ₐ[K] F) z i, g • base z i = base (g • z) i := by
    intro g z i
    unfold base
    rw [hp]
    rfl
  refine ⟨fun g r z a b _ => vector_equivariant M₀ M₁ β₀ β₁ p hp g r z a b,?_⟩
  intro g r z a b good
  exact hpMarkedTor_galois π κ S hs (fun i j => lift i j) base mark proj hl hb section_map
    kernel_map g r z (fun _ => b) good.1 (fun _ => good.2.2)

#print axioms vector_equivariant
#print axioms vector_tor_equivariant
end ManyNodeVectorModel
end
end Q484.JointCrystal
