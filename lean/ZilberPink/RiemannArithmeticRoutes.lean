import ZilberPink.YPUniversal
import ZilberPink.CharacterInvariant
import ZilberPink.EnergyPathOrbit

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace NormalCover

open Path.Homotopic.Quotient

variable {X G : Type} [TopologicalSpace X] [PathConnectedSpace X] [Group G]
  {z x y t : X} (ρ : FundamentalGroup X z →* G)

def start (z x : X) := mk (PathConnectedSpace.somePath z x)

def along (p : Path.Homotopic.Quotient x y) : G :=
  ρ (.fromPath (((start z x).trans p).trans (start z y).symm))

theorem along_refl : along ρ (.refl x) = 1 := by
  unfold along
  rw [trans_refl,trans_symm]
  exact map_one ρ

theorem along_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y t) :
    along ρ (p.trans q) = along ρ q * along ρ p := by
  unfold along
  rw [← map_mul]
  apply congrArg ρ
  change ((start z x).trans (p.trans q)).trans (start z t).symm =
    (((start z x).trans p).trans (start z y).symm).trans (((start z y).trans q).trans (start z t).symm)
  simp only [trans_assoc,← trans_assoc (start z y).symm (start z y),symm_trans,refl_trans]

theorem along_loop (g : FundamentalGroup X z) :
    along ρ g.toPath = (ρ (.fromPath (start z z)))⁻¹ * ρ g * ρ (.fromPath (start z z)) := by
  rw [mul_assoc,← map_inv,← map_mul,← map_mul]
  rfl

variable (h : HasBasis X)

def neighborhood (x : X) : Region x := by
  have he : Nonempty (Region x) := by
    obtain ⟨D,_,ho,hm,hc⟩ := h _ isOpen_univ x (mem_univ _)
    exact ⟨⟨D,hm,ho,hc⟩⟩
  exact Classical.choice he

def sheets : Energy.Characters.Sheets X (fun _ => G) where
  patch x := (neighborhood h x).carrier
  mem x := (neighborhood h x).mem
  opened x := (neighborhood h x).isOpen
  tr x y hy := Equiv.mulLeft (along ρ (mk ((neighborhood h x).route ⟨y,hy⟩)))
  self x a := by
    let D := neighborhood h x
    have he : mk (D.route ⟨x,D.mem⟩) = refl x :=
      eq_of_range D.simple _ (Path.refl x) (D.route_mem _) (by rintro _ ⟨_,rfl⟩; exact D.mem)
    change along ρ (mk (D.route ⟨x,D.mem⟩)) * a = a
    rw [he,along_refl,one_mul]
  agree x y hy := by
    let D := neighborhood h x
    let E := neighborhood h y
    obtain ⟨V,hV,hvo,hyV,hvc⟩ := h _ (D.isOpen.inter E.isOpen) y ⟨hy,E.mem⟩
    filter_upwards [hvo.mem_nhds hyV] with w hw hd he a
    obtain ⟨γ,hγ⟩ := hvc.isPathConnected.joinedIn y hyV w hw
    have h₁ : range γ ⊆ D.carrier ∩ E.carrier := by rintro _ ⟨u,rfl⟩; exact hV (hγ u)
    have h₂ := D.route_trans ⟨y,hy⟩ ⟨w,hd⟩ γ (h₁.trans inter_subset_left)
    have h₃ := eq_of_range E.simple γ (E.route ⟨w,he⟩) (h₁.trans inter_subset_right) (E.route_mem _)
    change along ρ (mk (D.route ⟨w,hd⟩)) * a = along ρ (mk (E.route ⟨w,he⟩)) * (along ρ (mk (D.route ⟨y,hy⟩)) * a)
    rw [← h₂,along_trans,h₃,mul_assoc]

def fromPath (p : Total z) : (sheets ρ h).Total := ⟨p.proj,along ρ p.path⟩

theorem continuous_fromPath : Continuous (fromPath ρ h) := by
  refine continuous_def.mpr fun U hU p hp => ?_
  let D := neighborhood h p.proj
  have he := hU (fromPath ρ h p) hp
  obtain ⟨V,hV,ho,hpV⟩ := mem_nhds_iff.mp he
  refine ⟨V ∩ D.carrier,ho.inter D.isOpen,⟨hpV,D.mem⟩,fun y γ hγ => ?_⟩
  have hy := hγ ⟨1,γ.target⟩
  have hh := hV hy.1 hy.2
  have ht := eq_of_range D.simple γ (D.route ⟨y,hy.2⟩) (hγ.trans inter_subset_right) (D.route_mem _)
  change Energy.Characters.Sheets.Total.mk y (along ρ (p.path.trans (mk γ))) ∈ U
  rw [along_trans,ht]
  exact hh

end NormalCover

end
end ZilberPink.RiemannCover
