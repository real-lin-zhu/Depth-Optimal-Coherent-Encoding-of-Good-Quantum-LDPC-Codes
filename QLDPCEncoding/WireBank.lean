import QLDPCEncoding.WireOrder
import QLDPCEncoding.GroupPlan

namespace QLDPCEncoding.AdditiveFFT

structure Bank where
  index : Index
  order : WireOrder index.carrier

namespace Bank

def empty : Bank := ⟨⟨Empty⟩,.empty⟩

def ofOrder {X : Type} (o : WireOrder X) : Bank :=
  ⟨@Index.mk X (Fintype.ofEquiv _ o.position.symm) o.dec,o⟩

def append (a b : Bank) : Bank :=
  ⟨⟨a.index.carrier ⊕ b.index.carrier⟩,a.order.append b.order⟩

def family {K : Type} [Fintype K] [DecidableEq K] (o : VisitOrder K) (f : K → Bank) : Bank :=
  ⟨⟨Σ i, (f i).index.carrier⟩,WireOrder.family (.labels o) fun i => (f i).order⟩

def address (b : Bank) : b.index.carrier ≃ Fin (Fintype.card b.index.carrier) :=
  b.order.position.trans (finCongr b.order.length)

end Bank
end QLDPCEncoding.AdditiveFFT
