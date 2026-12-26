import ZilberPink.Spectrum.Gathering.Records
import ZilberPink.Spectrum.Gathering.Poles

/-!
# Information sets and diagonal prices

A record is determined by each of its information sets. Replicating
records at translated poles and gathering an information set at each
pole gives an array from which one can extract a diagonal.

This proof adapts the copying and distant decoding arguments of
OpenAI, *Arithmetic tensor geometry*. The tangent argument here
needs no formula identifying the width with a Gaussian average.
-/

namespace ZilberPink.Spectrum.Code
noncomputable section
open Tensor
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [Fintype κ] [DecidableEq κ] [Nontrivial κ] [Fintype α]
    {K : Type*} [Field K] [NumberField K] {W : Config ℂ → ℝ}
    (F : ModularFamily K W) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (hm : F.IsMinimal)

include hw hd hm in
theorem price_add (p q : κ → ℂ) (b : α → κ → Fin 2) :
    price F (fun j => p j + q j) b ≤ price F p b + price F q b := by
  let B := ofRaw (array K b)
  let C := Config.of (fun j => p j + q j)
  have h := F.convex hw hd (1/2) (by norm_num) (by norm_num) B p q
  have h' := F.homogeneous_of_minimal hw hd hm (1/2) (by norm_num) C B
  have e : (fun j => (1-(1/2:ℝ)) • p j + (1/2:ℝ) • q j) =
      fun j => (1/2:ℝ) • (p j + q j) := funext fun _ => by module
  rw [e] at h
  change F.prices (C.move _) B ≤ _ at h
  rw [h'] at h
  unfold price
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos one_lt_two).le
  change F.prices C B ≤ F.prices (Config.of p) B + F.prices (Config.of q) B
  linarith only [h]

variable (b : α → κ → Fin 2) (I : ι → Finset κ)
  (d : ℕ) (hsize : Fintype.card α = 2^d)

def pairs : Finset (ι × κ) := Finset.univ.filter (fun v => v.2 ∈ I v.1)

omit [Nontrivial ι] [Nontrivial κ] [DecidableEq ι] in
theorem sum_pairs (f : ι × κ → ℝ) :
    ∑ v ∈ pairs I, f v = ∑ i, ∑ j ∈ I i, f (i,j) := by
  simp [pairs, Finset.sum_filter, Fintype.sum_prod_type]

/-- Any two records that agree at these bits agree everywhere. -/
def Decodes : Prop :=
  ∀ i t u, (∀ j ∈ I i, b t j = b u j) → t = u

include hw hd hm hsize in
theorem source_le (v : ι → ℂ) (x : κ → ℂ) :
    price F (fun u : ι × κ => v u.1 + x u.2) (fun t u => b t u.2) ≤
      d * W (Config.of v) + price F x b := by
  let f := (Prod.fst : ι × κ → ι)
  let g := (Prod.snd : ι × κ → κ)
  let c t u := b t (g u)
  refine (price_add F hw hd hm (v ∘ f) (x ∘ g) c).trans (add_le_add ?_ ?_)
  · rw [price_group]
    exact upper F hw _ _ d hsize
  rw [price_group]
  refine decrease F hw _ b _ (fun _ y _ => y) fun t j => ?_
  funext k
  exact (congrArg (b t) k.property).symm

include hw hsize in
theorem dest_ge (hdec : Decodes b I) (v : ι → ℂ) :
    d * W (Config.of v) ≤ price F (fun u : ι × κ => v u.1) (dest b (pairs I)) := by
  let f := (Prod.fst : ι × κ → ι)
  change _ ≤ price F (v ∘ f) _
  rw [price_group]
  refine lower F hw v _ d hsize fun i t t' he => hdec i t t' fun j hj => ?_
  have h := congrFun he (⟨(i,j),rfl⟩ : {u // f u = i})
  simpa only [group, dest, pairs, Finset.mem_filter, Finset.mem_univ, true_and, hj, if_true] using h

include hw hd hm hsize in
private theorem information_large (hι : 3 ≤ Fintype.card ι)
    (hI : ∀ i, (I i).card = d) (hdec : Decodes b I) (x : κ → ℂ) :
    W (Config.of (fun i => ∑ j ∈ I i, x j)) ≤ price F x b := by
  apply F.gather_limit hw hd (F.width_scale hw hd hm) hι x I d hI
  intro V hV
  obtain ⟨R,z,hR,hy⟩ := Gather.fit V x hV
  refine ⟨R,z,hR,fun t ht => ?_⟩
  let v i := t • V i
  let w i := (t+R) • V i + z
  let p (u : ι × κ) := v u.1 + x u.2
  let q (u : ι × κ) := w u.1
  have hv : W (Config.of v) = t * W (Config.of V) :=
    F.width_scale hw hd hm t ht.le (Config.of V)
  have hq : W (Config.of w) = (t+R) * W (Config.of V) :=
    (F.width_translate hw hd ((Config.of V).move ((t+R) • ·)) z).trans
      (F.width_scale hw hd hm _ (add_pos ht hR).le (Config.of V))
  have hu : ∑ u ∈ pairs I, charge W p q u ≤ ∑ i, ∑ j ∈ I i,
      (W (Config.of (Function.update (fun k => t • V k) i ((t+R) • V i + z - x j))) -
        t * W (Config.of V)) := by
    rw [sum_pairs]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    exact sub_le_sub (F.gather_charge hw hd V i ht hR (hy j))
      ((F.width_translate hw hd (Config.of v) (x j)).trans hv).ge
  have h := ((dest_ge F hw b I d hsize hdec w).trans
    (gather_records F hw b p q (pairs I))).trans
    (add_le_add (source_le F hw hd hm b d hsize v x) hu)
  rw [hv,hq] at h
  linarith only [h]

include hw hd hm hsize in
/-- The price of a binary array dominates the width of the
position sums for information sets with one bit per message bit. Repeating
poles allows even a two-element list to use the plane argument. -/
theorem information_width (hI : ∀ i, (I i).card = d)
    (hdec : Decodes b I) (x : κ → ℂ) :
    W (Config.of (fun i => ∑ j ∈ I i, x j)) ≤ price F x b := by
  let J : ι × Fin 3 → Finset κ := fun u => I u.1
  have hι : 3 ≤ Fintype.card (ι × Fin 3) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have := Fintype.card_pos (α := ι)
    omega
  refine le_trans ?_ (information_large F hw hd hm b J d hsize hι (fun u => hI u.1)
    (fun u => hdec u.1) x)
  exact F.width_le_of_range hw _ _ fun i => ⟨(i,0),rfl⟩

end
end ZilberPink.Spectrum.Code
