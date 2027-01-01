from check_five import certificate, order4
from check_d15 import local, order25
assert __debug__
assert order4(19)==order25(19)==9
assert certificate(19,2) and local(19,2)
print('Both local tests at 19 with h=2 passed. Orders of 4 and 25 are 9.')
