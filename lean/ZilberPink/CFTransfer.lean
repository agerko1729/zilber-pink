import ZilberPink.SPLoci
import ZilberPink.UFImageDimension
import ZilberPink.MTRegularQuotient
import ZilberPink.Cover

/-!
# Transfer through a locally closed embedding and a cover

Use actual Hodge orbit dimensions on the ambient variety.
A strict local Hodge quotient can lose orbit dimensions, but
the loss is nondecreasing on nested subvarieties. A constant
shift in the source orbit dimension is harmless.
-/

namespace ZilberPink.Coordinates.Variation

open Set Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

/-- Complex inputs, including those with several components. -/
def FiniteOptima : Prop := ∀ A : Set X, IsClosed A → (optima V.data.e (inside A)).Finite

variable {V} {W : Variation M s}

theorem FiniteOptima.quotient (h : V.FiniteOptima) (hs : M.Smooth) (hq : V.LocalHodgeQuotient W) :
    W.FiniteOptima := by
  intro A hA
  apply (h A hA).subset
  apply optima_subset_of_increments
  intro Z _ Y _ hlt
  have hi := hq.increment hs hlt.le
  change (W.data.a Y - sdim Y) - (W.data.a Z - sdim Z) ≤
    (V.data.a Y - sdim Y) - (V.data.a Z - sdim Z)
  omega

theorem FiniteOptima.shift (h : V.FiniteOptima) (c : ℤ)
    (he : ∀ Z, W.data.a Z = V.data.a Z + c) : W.FiniteOptima := by
  intro A hA
  have ht : optima W.data.e (inside A) = optima V.data.e (inside A) := by
    apply optima_shift c
    intro Z _
    change W.data.a Z - sdim Z = (V.data.a Z - sdim Z) + c
    rw [he]
    omega
  rw [ht]
  exact h A hA

variable {B : ModelObj} {U : Variation B.M s} {i : X → B.X}

theorem FiniteOptima.embedding (h : U.FiniteOptima) (hi : M.RegularInCharts B.M i)
    (he : IsEmbedding i) (hl : IsLocallyClosed (range i)) : (U.pullback hi).FiniteOptima := by
  intro A hA
  let d := B.label U.data.e
  have hg : (optima d (Graph.loci (closure (i '' A)))).Finite := by
    rw [← B.image_inside, optima_on_image]
    have hd : d ∘ B.sets = U.data.e := funext fun Z => B.label_apply _ Z
    rw [hd]
    exact (h _ isClosed_closure).image _
  have hf := Graph.finite_optima he hl hA hg
  have hd : d ∘ Graph.embedding he = (U.pullback hi).data.e := by
    funext Z
    change B.label U.data.e (hi.imageClosure Z : Set B.X) = _
    rw [B.label_apply]
    change U.data.a (hi.imageClosure Z) - sdim (hi.imageClosure Z) = (U.pullback hi).data.a Z - sdim Z
    rw [(U.pullback_ranks hi B.smooth Z).2, hi.sdim_imageClosure_eq_of_injOn Z he.injective.injOn]
  rwa [hd] at hf

variable {T K : Type} [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ}
    {N : ProjectiveModel T m} {f : T → X} [Group K] [Finite K] [MulAction K T] [ContinuousConstSMul K T]

theorem FiniteOptima.of_cover (hs : M.Smooth) (hf : N.RegularInCharts M f)
    (hc : IsClosedMap f) (ho : Function.Surjective f)
    (hk : ∀ x y, f x = f y → ∃ g : K, g • x = y) (h : (V.pullback hf).FiniteOptima) :
    V.FiniteOptima := by
  letI := N.noetherian
  let q := Cover.q f hf.continuous hc
  have he : V.data.e ∘ q = (V.pullback hf).data.e := by
    funext Z
    have hz : hf.imageClosure Z = q Z := SetLike.coe_injective (hc _ Z.isClosed).closure_eq
    change V.data.a (q Z) - sdim (q Z) = (V.pullback hf).data.a Z - sdim Z
    rw [(V.pullback_ranks hf hs Z).2, hz, show sdim (q Z) = sdim Z from Cover.sdim_eq f hf.continuous hc hk Z]
  intro A hA
  have hh := optima_subset_image q V.data.e (Cover.image_inside f hf.continuous hc ho A)
    (fun _ _ _ _ ht => Cover.strictMono f hf.continuous hc hk ht)
  rw [he] at hh
  exact ((h _ (hA.preimage hf.continuous)).image q).subset hh

end ZilberPink.Coordinates.Variation
