import Q484.CrystalFull.TransportSubOpen
namespace Q484.Crystal
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
set_option maxHeartbeats 2400000

noncomputable def transportSubSingle (R S : Subalgebra k K)
    (a b : S) (na : a ≠ 0) (nb : b ≠ 0)
    (hab : IsCoprime a b) (ea : R ⊔ S = transportOpen S (a:K)) :
    transportSubH1 R S ≃ₗ[k] transportSubH1 R (transportOpen S (b:K)) := by
  let T := R ⊔ S
  let V := transportOpen S (b:K)
  let W := R ⊔ V
  have rt : R ≤ T := le_sup_left
  letI := transportAlg rt
  letI := transportBaseTower rt
  have st : S ≤ T := le_sup_right
  letI := transportAlg st
  letI := transportBaseTower st
  have sv : S ≤ V := le_sup_left
  letI := transportAlg sv
  letI := transportBaseTower sv
  have rwIncl : R ≤ W := le_sup_left
  letI := transportAlg rwIncl
  letI := transportBaseTower rwIncl
  have vw : V ≤ W := le_sup_right
  letI := transportAlg vw
  letI := transportBaseTower vw
  have sw : S ≤ W := sv.trans vw
  letI := transportAlg sw
  letI := transportBaseTower sw
  have tw : T ≤ W := sup_le rwIncl sw
  letI := transportAlg tw
  letI := transportBaseTower tw
  letI := transportSubTower rt tw
  letI := transportSubTower st tw
  letI := transportSubTower sv vw
  have ew := transport_sup_product S R a b na nb ((sup_comm S R).trans ea)
  letI := transportSubAway st a na ea
  letI := transportSubAway sv b nb rfl
  letI := transportSubAway sw (a*b) (mul_ne_zero na nb) ((sup_comm R V).trans ew.1)
  letI := transportSubAway vw (algebraMap S V a)
    (fun h => na (Subtype.ext (congrArg (fun x : V => x.val) h))) ((sup_comm R V).trans ew.2)
  exact (curveCechForms k R S T).trans <|
    (transportRefine k R S T V W a b hab).trans (curveCechForms k R V W).symm

end Q484.Crystal
